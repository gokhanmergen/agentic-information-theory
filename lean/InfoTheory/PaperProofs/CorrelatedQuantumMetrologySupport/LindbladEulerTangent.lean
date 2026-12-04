import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerKraus
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladSuperoperator
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.ControlledTangentProductExp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.Mul

/-! Analytic derivatives of the trace-preserving Lindblad Euler step.
The smooth channel formula combines the two jump square roots before
taking a duration derivative. -/

open ContinuousLinearMap
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

private theorem hasDerivAt_mulLeftRight₂ {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {f g : ℝ → R} {f' g' : R} {u : ℝ}
    (hf : HasDerivAt f f' u) (hg : HasDerivAt g g' u) :
    HasDerivAt (fun w => mulLeftRight ℝ R (f w) (g w))
      (mulLeftRight ℝ R f' (g u) + mulLeftRight ℝ R (f u) g') u := by
  simpa only [add_comm] using! (mulLeftRight ℝ R).hasDerivAt_of_bilinear (fun _ => hf) (fun _ => hg)


variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

local instance : NormedAlgebra ℝ (Matrix S S ℂ) :=
  NormedAlgebra.restrictScalars ℝ ℂ _

private def realDiagonalCLM : (S → ℝ) →L[ℝ] Matrix S S ℂ :=
  ({
    toFun := fun v => Matrix.diagonal fun i => (v i : ℂ)
    map_add' := by intro a b; simp [Matrix.diagonal_add]
    map_smul' := by
      intro r a
      rw [← Matrix.diagonal_smul]
      congr 1
      funext i
      exact Complex.ofReal_mul _ _
  } : (S → ℝ) →ₗ[ℝ] Matrix S S ℂ).toContinuousLinearMap

private def matrixAdjointRealCLM : Matrix S S ℂ →L[ℝ] Matrix S S ℂ :=
  ({
    toFun := Matrix.conjTranspose
    map_add' := Matrix.conjTranspose_add
    map_smul' := by intro r A; simp [Matrix.conjTranspose_smul]
  } : Matrix S S ℂ →ₗ[ℝ] Matrix S S ℂ).toContinuousLinearMap

private abbrev sandwichCLM (A B : Matrix S S ℂ) : Matrix S S ℂ →L[ℝ] Matrix S S ℂ :=
  ContinuousLinearMap.mulLeftRight ℝ _ A B

private abbrev sandwich (A : Matrix S S ℂ) : Matrix S S ℂ →L[ℝ] Matrix S S ℂ :=
  sandwichCLM A Aᴴ

private abbrev sandwichDerivative (A D : Matrix S S ℂ) :
    Matrix S S ℂ →L[ℝ] Matrix S S ℂ :=
  sandwichCLM D Aᴴ + sandwichCLM A Dᴴ

private theorem hasDerivAt_sandwich {A : ℝ → Matrix S S ℂ} {D : Matrix S S ℂ}
    {u : ℝ} (h : HasDerivAt A D u) :
    HasDerivAt (fun w => sandwich (A w)) (sandwichDerivative (A u) D) u := by
  have hAdj : HasDerivAt (fun w => (A w)ᴴ) Dᴴ u :=
    (matrixAdjointRealCLM (S := S)).hasFDerivAt.comp_hasDerivAt u h
  exact hasDerivAt_mulLeftRight₂ h hAdj

@[simp]
theorem lindbladStepNormalizer_zero (G : Matrix S S ℂ) (hG : G.PosSemidef) :
    lindbladStepNormalizer G hG 0 = 1 := by
  unfold lindbladStepNormalizer
  simp

/-- The right-hand normalization has a genuine two-sided derivative at zero. -/
theorem lindbladStepNormalizer_hasDerivAt_zero (G : Matrix S S ℂ) (hG : G.PosSemidef) :
    HasDerivAt (lindbladStepNormalizer G hG) ((-1 / 2 : ℝ) • G) 0 := by
  let v := hG.isHermitian.eigenvalues
  let U := Unitary.conjStarAlgAut ℂ (Matrix S S ℂ) hG.isHermitian.eigenvectorUnitary
  let C : Matrix S S ℂ →L[ℝ] Matrix S S ℂ :=
    (U.toAlgEquiv.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  let F (δ : ℝ) (i : S) := (Real.sqrt (1 + δ * v i))⁻¹
  have hF : HasDerivAt F (fun i => (-1 / 2 : ℝ) * v i) 0 := by
    apply hasDerivAt_pi.2
    intro i
    have hA : HasDerivAt (fun δ : ℝ => 1 + δ * v i) (v i) 0 :=
      HasDerivAt.const_add 1 (hasDerivAt_mul_const (v i))
    have hS := hA.sqrt (by simp)
    convert hS.inv (by simp) using 1
    simp
    ring
  have hD := (realDiagonalCLM (S := S)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF
  have hC := C.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hD
  have hG' : G = U (Matrix.diagonal fun i => (v i : ℂ)) := by
    simpa only [U, v, RCLike.ofReal_eq_complex_ofReal, Function.comp_def]
      using hG.isHermitian.spectral_theorem
  have hd : C (realDiagonalCLM (fun i => (-1 / 2 : ℝ) * v i)) = (-1 / 2 : ℝ) • G := by
    have hc : C (realDiagonalCLM v) = G := hG'.symm
    rw [← hc, ← C.map_smul, ← realDiagonalCLM.map_smul]
    rfl
  rw [← hd]
  exact hC

private abbrev signalDirection (H : Matrix S S ℂ) (u : ℝ) : Matrix S S ℂ :=
  (-Complex.I * (u : ℂ)) • H

@[simp]
theorem lindbladStepSignalUnitary_zero (H : Matrix S S ℂ) (ω : ℝ) :
    lindbladStepSignalUnitary H ω 0 = 1 := by
  simp [lindbladStepSignalUnitary]

omit [Fintype S] [DecidableEq S] in
private theorem signalDirection_adjoint (H : Matrix S S ℂ) (hH : H.IsHermitian) (u : ℝ) :
    (signalDirection H u)ᴴ = -signalDirection H u := by
  change (((-Complex.I * (u : ℂ)) • H)ᴴ) = -((-Complex.I * (u : ℂ)) • H)
  rw [Matrix.conjTranspose_smul, hH.eq, ← neg_smul]
  congr 1
  simp

private theorem hasDerivAt_signal_time (H : Matrix S S ℂ) (ω : ℝ) :
    HasDerivAt (lindbladStepSignalUnitary H ω) (signalDirection H ω) 0 := by
  have h : lindbladStepSignalUnitary H ω =
      fun δ : ℝ => NormedSpace.exp (δ • signalDirection H ω) := by
    funext δ
    unfold lindbladStepSignalUnitary
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal, smul_smul]
    rw [show -Complex.I * (ω : ℂ) * (δ : ℂ) = (δ : ℂ) * (-Complex.I * (ω : ℂ)) by ring]
  rw [h]
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
    hasDerivAt_exp_smul_const (signalDirection H ω) (0 : ℝ)

private theorem hasDerivAt_signal_frequency (H : Matrix S S ℂ) (ω δ : ℝ) :
    HasDerivAt (fun w => lindbladStepSignalUnitary H w δ)
      (lindbladStepSignalUnitary H ω δ * signalDirection H δ) ω := by
  have h (w : ℝ) : lindbladStepSignalUnitary H w δ =
      NormedSpace.exp (w • signalDirection H δ) := by
    unfold lindbladStepSignalUnitary
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal, smul_smul]
    rw [show -Complex.I * (w : ℂ) * (δ : ℂ) = (w : ℂ) * (-Complex.I * (δ : ℂ)) by ring]
  rw [funext h, h ω]
  exact hasDerivAt_exp_smul_const (signalDirection H δ) ω

private abbrev eulerBase (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω δ : ℝ) :
    Matrix S S ℂ := lindbladEulerKraus H J ω δ none

private theorem hasDerivAt_eulerBase_frequency (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (ω δ : ℝ) :
    HasDerivAt (fun w => eulerBase H J w δ) (eulerBase H J ω δ * signalDirection H δ) ω := by
  let N := lindbladStepNormalizer (lindbladJumpGram J) (lindbladJumpGram_posSemidef J) δ
  exact ((hasDerivAt_signal_frequency H ω δ).const_mul N).congr_deriv
    (Matrix.mul_assoc N (lindbladStepSignalUnitary H ω δ) (signalDirection H δ)).symm

/-- At fixed duration, every normalized Euler Kraus operator has the same right generator
for its actual frequency derivative. -/
theorem lindbladEulerKraus_hasDerivAt_frequency (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (ω δ : ℝ) (k : Option K) :
    HasDerivAt (fun w => lindbladEulerKraus H J w δ k)
      (lindbladEulerKraus H J ω δ k * ((-Complex.I * (δ : ℂ)) • H)) ω := by
  have h := hasDerivAt_eulerBase_frequency H J ω δ
  cases k with
  | none => exact h
  | some k =>
    have hj := (h.const_mul (J k)).fun_const_smul (Real.sqrt δ : ℂ)
    apply hj.congr_deriv
    change (Real.sqrt δ : ℂ) • (J k * (eulerBase H J ω δ * signalDirection H δ)) =
      ((Real.sqrt δ : ℂ) • (J k * eulerBase H J ω δ)) * signalDirection H δ
    rw [Matrix.smul_mul, Matrix.mul_assoc]

private theorem eulerBase_zero (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω : ℝ) :
    eulerBase H J ω 0 = 1 := by
  change lindbladStepNormalizer _ (lindbladJumpGram_posSemidef J) 0 *
    lindbladStepSignalUnitary H ω 0 = 1
  simp

private theorem hasDerivAt_eulerBase_time (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω : ℝ) :
    HasDerivAt (eulerBase H J ω) ((-1 / 2 : ℝ) • lindbladJumpGram J + signalDirection H ω) 0 := by
  have h := (lindbladStepNormalizer_hasDerivAt_zero _ (lindbladJumpGram_posSemidef J)).mul
    (hasDerivAt_signal_time H ω)
  apply h.congr_deriv
  rw [lindbladStepNormalizer_zero, lindbladStepSignalUnitary_zero, mul_one, one_mul]

/-- The smooth form of the Euler channel. The duration appears linearly in the jump
probability, so the derivative at zero requires no differentiability of `sqrt δ` there. -/
def lindbladEulerStep (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω δ : ℝ) :
    Matrix S S ℂ →L[ℝ] Matrix S S ℂ :=
  sandwich (eulerBase H J ω δ) +
    δ • ∑ k, sandwich (J k * eulerBase H J ω δ)

theorem lindbladEulerStep_apply_kraus (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (ω δ : ℝ) (hδ : 0 ≤ δ) (ρ : Matrix S S ℂ) :
    lindbladEulerStep H J ω δ ρ =
      ∑ k : Option K, lindbladEulerKraus H J ω δ k * ρ * (lindbladEulerKraus H J ω δ k)ᴴ := by
  rw [Fintype.sum_option]
  simp only [lindbladEulerStep, add_apply, smul_apply,
    sum_apply, mulLeftRight_apply]
  rw [Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [lindbladEulerKraus, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two]
  rw [show (Real.sqrt δ : ℂ) ^ 2 = (δ : ℂ) from by exact_mod_cast Real.sq_sqrt hδ]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  rfl

/-- The trace-preserving Euler channel in the numbered finite Kraus representation. -/
def lindbladEulerChannel {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (J : K → Matrix (Fin d) (Fin d) ℂ) (ω δ : ℝ) (hδ : 0 ≤ δ) : InfoTheory.QuantumChannel d d :=
  indexedKrausChannel (Equiv.refl _) (Equiv.refl _) (lindbladEulerKraus H J ω δ)
    (lindbladEulerKraus_complete H hH J ω δ hδ)

theorem lindbladEulerChannel_apply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (J : K → Matrix (Fin d) (Fin d) ℂ) (ω δ : ℝ) (hδ : 0 ≤ δ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (lindbladEulerChannel H hH J ω δ hδ).applyMat ρ = lindbladEulerStep H J ω δ ρ := by
  rw [lindbladEulerStep_apply_kraus H J ω δ hδ]
  simpa only [lindbladEulerChannel, Matrix.reindex_refl_refl] using
    indexedKrausChannel_apply (Equiv.refl _) (Equiv.refl _) (lindbladEulerKraus H J ω δ)
      (lindbladEulerKraus_complete H hH J ω δ hδ) ρ

@[simp]
theorem lindbladEulerStep_zero (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω : ℝ) :
    lindbladEulerStep H J ω 0 = 1 := by
  exact ContinuousLinearMap.ext fun ρ => by
    simp [lindbladEulerStep, eulerBase_zero]

private theorem sandwichDerivative_signal (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (A : Matrix S S ℂ) (δ : ℝ) :
    sandwichDerivative A (A * signalDirection H δ) =
      sandwich A * (δ • matrixLindbladFrequencyTangent H) := by
  apply ContinuousLinearMap.ext
  intro ρ
  have hdir :
      (δ • matrixLindbladFrequencyTangent H) ρ =
        signalDirection H δ * ρ - ρ * signalDirection H δ := by
    change δ • ((-Complex.I) • (H * ρ - ρ * H)) = _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal, smul_smul,
      show (δ : ℂ) * (-Complex.I) = -Complex.I * (δ : ℂ) by ring]
    simp only [smul_sub, Matrix.smul_mul, Matrix.mul_smul]
  simp only [add_apply, mulLeftRight_apply, mul_apply_eq_comp, Matrix.conjTranspose_mul,
    signalDirection_adjoint H hH, hdir, sub_eq_add_neg]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- The exact frequency tangent of the Euler channel. -/
def lindbladEulerFrequencyTangent (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω δ : ℝ) :
    Matrix S S ℂ →L[ℝ] Matrix S S ℂ :=
  lindbladEulerStep H J ω δ * (δ • matrixLindbladFrequencyTangent H)

set_option maxHeartbeats 1000000 in
theorem lindbladEulerStep_hasDerivAt_frequency (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) (ω δ : ℝ) :
    HasDerivAt (fun w => lindbladEulerStep H J w δ) (lindbladEulerFrequencyTangent H J ω δ) ω := by
  let B := eulerBase H J ω δ
  let A := signalDirection H δ
  have hB := hasDerivAt_eulerBase_frequency H J ω δ
  have hJ (k : K) : HasDerivAt (fun w => J k * eulerBase H J w δ) (J k * B * A) ω := by
    simpa [B, A, Matrix.mul_assoc] using hB.const_mul (J k)
  let F (k : K) (w : ℝ) := sandwich (J k * eulerBase H J w δ)
  let DF (k : K) := sandwichDerivative (J k * B) (J k * B * A)
  have hsum : HasDerivAt (fun w => ∑ k, F k w) (∑ k, DF k) ω :=
    HasDerivAt.fun_sum (A := F) (A' := DF) (u := Finset.univ) fun k _ =>
      hasDerivAt_sandwich (hJ k)
  have hScaled : HasDerivAt (fun w => δ • ∑ k, F k w) (δ • ∑ k, DF k) ω :=
    HasDerivAt.fun_const_smul (F := Matrix S S ℂ →L[ℝ] Matrix S S ℂ) δ hsum
  have h := HasDerivAt.fun_add (F := Matrix S S ℂ →L[ℝ] Matrix S S ℂ)
    (hasDerivAt_sandwich hB) hScaled
  exact h.congr_deriv (by
    simp only [lindbladEulerStep, lindbladEulerFrequencyTangent, B, A, DF,
      sandwichDerivative_signal H hH, add_mul]
    apply ContinuousLinearMap.ext
    intro ρ
    simp only [mul_apply_eq_comp, add_apply, smul_apply, sum_apply])

@[simp]
theorem lindbladEulerFrequencyTangent_zero (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω : ℝ) :
    lindbladEulerFrequencyTangent H J ω 0 = 0 := by
  rw [lindbladEulerFrequencyTangent, lindbladEulerStep_zero, one_mul]
  exact zero_smul ℝ (matrixLindbladFrequencyTangent H)

private theorem euler_time_generator (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) (ω : ℝ) :
    sandwichDerivative 1 ((-1 / 2 : ℝ) • lindbladJumpGram J + signalDirection H ω) +
      ∑ k, sandwich (J k) = matrixLindbladianCLM H J ω := by
  apply ContinuousLinearMap.ext
  intro ρ
  let G := lindbladJumpGram J
  have hG : Gᴴ = G := (lindbladJumpGram_posSemidef J).isHermitian.eq
  have hA : (((-1 / 2 : ℝ) • G + signalDirection H ω))ᴴ =
      (-1 / 2 : ℝ) • G - signalDirection H ω := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial, hG,
      signalDirection_adjoint H hH]
    rfl
  have hS : (∑ k, matrixDissipator (J k) ρ) =
      (∑ k, J k * ρ * (J k)ᴴ) - (1 / 2 : ℂ) • (G * ρ + ρ * G) := by
    simp only [matrixDissipator, Finset.sum_sub_distrib, ← Finset.smul_sum,
      Finset.sum_add_distrib, G, lindbladJumpGram, Matrix.sum_mul, Matrix.mul_sum]
  have hhalf : (-1 / 2 : ℝ) • G = -((1 / 2 : ℂ) • G) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
      ← neg_smul]
    norm_num
  change (sandwichDerivative 1 ((-1 / 2 : ℝ) • G + signalDirection H ω) +
    ∑ k, sandwich (J k)) ρ = _
  simp only [add_apply, sum_apply, mulLeftRight_apply, matrixLindbladianCLM_apply,
    matrixLindbladian, hS, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  rw [hA, hhalf]
  simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_neg]
  abel

set_option maxHeartbeats 1000000 in
/-- The duration derivative of the trace-preserving step is the physical generator. -/
theorem lindbladEulerStep_hasDerivAt_time_zero (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) (ω : ℝ) :
    HasDerivAt (lindbladEulerStep H J ω) (matrixLindbladianCLM H J ω) 0 := by
  let A := (-1 / 2 : ℝ) • lindbladJumpGram J + signalDirection H ω
  have hB := hasDerivAt_eulerBase_time H J ω
  have hJ (k : K) : HasDerivAt (fun δ => J k * eulerBase H J ω δ) (J k * A) 0 :=
    hB.const_mul (J k)
  let F (k : K) (δ : ℝ) := sandwich (J k * eulerBase H J ω δ)
  let DF (k : K) := sandwichDerivative (J k * eulerBase H J ω 0) (J k * A)
  have hsum : HasDerivAt (fun δ => ∑ k, F k δ) (∑ k, DF k) 0 :=
    HasDerivAt.fun_sum (A := F) (A' := DF) (u := Finset.univ) fun k _ =>
      hasDerivAt_sandwich (hJ k)
  have hScaled : HasDerivAt (fun δ : ℝ => δ • ∑ k, F k δ)
      ((0 : ℝ) • (∑ k, DF k) + (1 : ℝ) • (∑ k, F k 0)) 0 :=
    HasDerivAt.fun_smul (F := Matrix S S ℂ →L[ℝ] Matrix S S ℂ) (hasDerivAt_id' (0 : ℝ)) hsum
  have h := HasDerivAt.fun_add (F := Matrix S S ℂ →L[ℝ] Matrix S S ℂ)
    (hasDerivAt_sandwich hB) hScaled
  have hzero : (0 : ℝ) • (∑ k, DF k) = 0 := zero_smul ℝ (∑ k, DF k)
  exact h.congr_deriv (by
    simpa only [hzero, zero_add, one_smul, F, eulerBase_zero, mul_one]
      using euler_time_generator H hH J ω)

/-- The duration derivative of the actual frequency tangent is the signal commutator. -/
theorem lindbladEulerFrequencyTangent_hasDerivAt_time_zero (H : Matrix S S ℂ)
    (hH : H.IsHermitian) (J : K → Matrix S S ℂ) (ω : ℝ) :
    HasDerivAt (lindbladEulerFrequencyTangent H J ω) (matrixLindbladFrequencyTangent H) 0 := by
  let D := matrixLindbladFrequencyTangent H
  have hD : HasDerivAt (fun δ : ℝ => δ • D) D 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const D
  have h := (lindbladEulerStep_hasDerivAt_time_zero H hH J ω).clm_comp hD
  apply h.congr_deriv
  have hzero : (0 : ℝ) • D = 0 := zero_smul ℝ D
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
    lindbladEulerStep_zero, hzero, mul_zero, zero_add, one_mul]

/-- Powers of the normalized Euler channel and their actual frequency derivatives converge
jointly in operator norm to the physical Lindblad semigroup. -/
theorem tendsto_lindbladEulerStep_pow_and_frequency_deriv (H : Matrix S S ℂ)
    (hH : H.IsHermitian) (J : K → Matrix S S ℂ) (ω : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun m : ℕ =>
        (lindbladEulerStep H J ω (t / m) ^ m,
          deriv (fun w : ℝ => lindbladEulerStep H J w (t / m) ^ m) ω))
      Filter.atTop (𝓝 (matrixLindbladEvolution H J ω t,
        deriv (fun w : ℝ => matrixLindbladEvolution H J w t) ω)) := by
  have h := tendsto_step_pow_and_frequency_deriv_exp (step := fun δ w => lindbladEulerStep H J w δ)
    (dStep := lindbladEulerFrequencyTangent H J ω)
    (L := matrixLindbladianCLM H J 0) (D := matrixLindbladFrequencyTangent H) ω
    (lindbladEulerStep_zero H J ω) (lindbladEulerFrequencyTangent_zero H J ω)
    (by rw [← matrixLindbladianCLM_affine H J ω]
        exact (lindbladEulerStep_hasDerivAt_time_zero H hH J ω).hasDerivWithinAt)
    (lindbladEulerFrequencyTangent_hasDerivAt_time_zero H hH J ω).hasDerivWithinAt
    (fun δ _ => lindbladEulerStep_hasDerivAt_frequency H hH J ω δ) ht
  have hPath : (fun w : ℝ => NormedSpace.exp
      (t • (matrixLindbladianCLM H J 0 + w • matrixLindbladFrequencyTangent H))) =
      fun w : ℝ => matrixLindbladEvolution H J w t := by
    funext w
    rw [matrixLindbladEvolution, matrixLindbladianCLM_affine H J w]
  rw [hPath, congrFun hPath ω] at h
  exact h

end

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladStepNormalizer_zero,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladStepNormalizer_hasDerivAt_zero,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladStepSignalUnitary_zero,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerKraus_hasDerivAt_frequency,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerStep_apply_kraus,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerChannel_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerStep_zero,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerStep_hasDerivAt_frequency,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerFrequencyTangent_zero,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerStep_hasDerivAt_time_zero,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerFrequencyTangent_hasDerivAt_time_zero,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tendsto_lindbladEulerStep_pow_and_frequency_deriv] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
