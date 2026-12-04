import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Gaussian posterior within a message cell

Gaussian damping gives an integrable bound for the tilted moments and
their derivatives on every bounded parameter set. Positive volume of the
cell then gives strict positivity of the partition function.
-/

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped RealInnerProductSpace Topology ContDiff

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The unnormalized density of the tilted Gaussian on the message cell. -/
noncomputable def gaussianCellWeight (a : ℝ) (θ x : E) : ℝ :=
  Real.exp (⟪x, θ⟫ - a * ‖x‖ ^ 2)

/-- The normalizing constant of the posterior on the encoder cell. -/
noncomputable def gaussianCellPartition (A : Set E) (a : ℝ) (θ : E) : ℝ :=
  ∫ x in A, gaussianCellWeight a θ x

/-- The vector-valued numerator of the conditional mean. -/
noncomputable def gaussianCellFirstMoment (A : Set E) (a : ℝ) (θ : E) : E :=
  ∫ x in A, gaussianCellWeight a θ x • x

/-- The posterior mean in the natural parameter, prior to side-information scaling. -/
noncomputable def gaussianCellMean (A : Set E) (a : ℝ) (θ : E) : E :=
  (gaussianCellPartition A a θ)⁻¹ • gaussianCellFirstMoment A a θ

private theorem integrable_gaussianNorm {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E => Real.exp (-a * ‖x‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (a : ℂ)) (by simpa using ha) 0 (0 : E)
  simpa [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp] using h.re

private noncomputable def gaussianMomentEnvelope (a R : ℝ) (k : ℕ) (x : E) :=
  (k.factorial : ℝ) * Real.exp ((R + 1)^2 / (2*a)) * Real.exp (-(a/2) * ‖x‖ ^ 2)

private theorem integrable_gaussianMomentEnvelope {a : ℝ} (ha : 0 < a)
    (R : ℝ) (k : ℕ) :
    Integrable (gaussianMomentEnvelope a R k : E → ℝ) :=
  (integrable_gaussianNorm (half_pos ha)).const_mul _

/-- Gaussian damping dominates all polynomial moments uniformly for bounded natural parameters. -/
private theorem gaussianCellWeight_mul_pow_le {a R : ℝ} (ha : 0 < a)
    {θ : E} (hθ : ‖θ‖ ≤ R) (x : E) (k : ℕ) :
    gaussianCellWeight a θ x * ‖x‖ ^ k ≤ gaussianMomentEnvelope a R k x := by
  have hdot : ⟪x, θ⟫ ≤ ‖x‖ * R :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hθ (norm_nonneg _))
  have hpow : ‖x‖ ^ k ≤ (k.factorial : ℝ) * Real.exp ‖x‖ := by
    have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    simpa [mul_comm] using (div_le_iff₀ hk).mp (Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) k)
  have hquad : (R + 1) * ‖x‖ - a * ‖x‖ ^ 2 ≤ (R + 1)^2 / (2*a) - (a/2) * ‖x‖ ^ 2 := by
    have h : (R + 1) * ‖x‖ - (a/2) * ‖x‖ ^ 2 ≤ (R + 1)^2 / (2*a) := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [sq_nonneg (a * ‖x‖ - (R+1))]
    linarith
  calc
    gaussianCellWeight a θ x * ‖x‖ ^ k
        ≤ gaussianCellWeight a θ x * ((k.factorial : ℝ) * Real.exp ‖x‖) :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * Real.exp (⟪x, θ⟫ - a * ‖x‖ ^ 2 + ‖x‖) := by
      rw [Real.exp_add, gaussianCellWeight]
      ring
    _ ≤ (k.factorial : ℝ) * Real.exp ((R + 1)^2 / (2*a) - (a/2) * ‖x‖ ^ 2) := by
      gcongr
      linarith
    _ = gaussianMomentEnvelope a R k x := by
      unfold gaussianMomentEnvelope
      rw [sub_eq_add_neg, Real.exp_add, neg_mul]
      ring

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem integrable_gaussianCellCoefficient (A : Set E) {a : ℝ} (ha : 0 < a)
    (θ : E) {B : E → F} (hB : Continuous B) {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hgrowth : ∀ x, ‖B x‖ ≤ C * ‖x‖ ^ k) :
    Integrable (fun x => gaussianCellWeight a θ x • B x) (volume.restrict A) := by
  refine ((integrable_gaussianMomentEnvelope ha ‖θ‖ k).const_mul C).restrict.mono'
    (show AEStronglyMeasurable (fun x => gaussianCellWeight a θ x • B x) (volume.restrict A) from
      (show Continuous (fun x => gaussianCellWeight a θ x • B x) by
        unfold gaussianCellWeight
        fun_prop).aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [norm_smul, Real.norm_eq_abs,
    abs_of_pos (show 0 < gaussianCellWeight a θ x from Real.exp_pos _)]
  calc
    gaussianCellWeight a θ x * ‖B x‖ ≤ gaussianCellWeight a θ x * (C * ‖x‖ ^ k) :=
      mul_le_mul_of_nonneg_left (hgrowth x) (Real.exp_pos _).le
    _ = C * (gaussianCellWeight a θ x * ‖x‖ ^ k) := by ring
    _ ≤ C * gaussianMomentEnvelope a ‖θ‖ k x :=
      mul_le_mul_of_nonneg_left (gaussianCellWeight_mul_pow_le ha le_rfl x k) hC

private noncomputable def gaussianCellCoefficientDeriv (B : E → F) (x : E) : E →L[ℝ] F :=
  (innerSL ℝ x).smulRight (B x)

private theorem continuous_gaussianCellCoefficientDeriv {B : E → F} (hB : Continuous B) :
    Continuous (gaussianCellCoefficientDeriv B) := by
  unfold gaussianCellCoefficientDeriv
  exact ((ContinuousLinearMap.smulRightL ℝ E F).continuous.comp
    (innerSL ℝ (E := E)).continuous).clm_apply hB

private theorem norm_gaussianCellCoefficientDeriv_le {B : E → F} {C : ℝ} (k : ℕ)
    (hgrowth : ∀ x, ‖B x‖ ≤ C * ‖x‖ ^ k) (x : E) :
    ‖gaussianCellCoefficientDeriv B x‖ ≤ C * ‖x‖ ^ (k + 1) := by
  calc
    _ = ‖x‖ * ‖B x‖ := by rw [gaussianCellCoefficientDeriv, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    _ ≤ ‖x‖ * (C * ‖x‖ ^ k) := mul_le_mul_of_nonneg_left (hgrowth x) (norm_nonneg _)
    _ = _ := by rw [pow_succ]; ring

private theorem hasFDerivAt_gaussianCellWeight (a : ℝ) (x θ : E) :
    HasFDerivAt (fun t => gaussianCellWeight a t x)
      (gaussianCellWeight a θ x • innerSL ℝ x) θ := by
  exact ((innerSL ℝ x).hasFDerivAt.sub_const (a * ‖x‖ ^ 2)).exp

variable [CompleteSpace F]

private theorem hasFDerivAt_gaussianCellIntegral (A : Set E) {a : ℝ} (ha : 0 < a)
    (θ : E) {B : E → F} (hB : Continuous B) {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hgrowth : ∀ x, ‖B x‖ ≤ C * ‖x‖ ^ k) :
    HasFDerivAt (fun t => ∫ x in A, gaussianCellWeight a t x • B x)
      (∫ x in A, gaussianCellWeight a θ x • gaussianCellCoefficientDeriv B x) θ := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball θ 1)
    (bound := fun x => C * gaussianMomentEnvelope a (‖θ‖ + 1) (k+1) x)
    (Metric.ball_mem_nhds θ zero_lt_one)
  · exact Filter.Eventually.of_forall fun t =>
      (integrable_gaussianCellCoefficient A ha t hB hC k hgrowth).aestronglyMeasurable
  · exact integrable_gaussianCellCoefficient A ha θ hB hC k hgrowth
  · exact (integrable_gaussianCellCoefficient A ha θ
      (continuous_gaussianCellCoefficientDeriv hB) hC (k+1)
      (norm_gaussianCellCoefficientDeriv_le k hgrowth)).aestronglyMeasurable
  · filter_upwards with x t ht
    have hnorm : ‖t‖ ≤ ‖θ‖ + 1 := by
      have hd : ‖t - θ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ht
      calc
        ‖t‖ = ‖(t - θ) + θ‖ := by rw [sub_add_cancel]
        _ ≤ ‖t - θ‖ + ‖θ‖ := norm_add_le _ _
        _ ≤ ‖θ‖ + 1 := by linarith
    simp only [norm_smul, Real.norm_eq_abs,
      abs_of_pos (show 0 < gaussianCellWeight a t x from Real.exp_pos _)]
    calc
      gaussianCellWeight a t x * ‖gaussianCellCoefficientDeriv B x‖
        ≤ gaussianCellWeight a t x * (C * ‖x‖ ^ (k+1)) :=
        mul_le_mul_of_nonneg_left (norm_gaussianCellCoefficientDeriv_le k hgrowth x)
          (Real.exp_pos _).le
      _ = C * (gaussianCellWeight a t x * ‖x‖ ^ (k+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (gaussianCellWeight_mul_pow_le ha hnorm x _) hC
  · exact ((integrable_gaussianMomentEnvelope ha (‖θ‖+1) (k+1)).const_mul C).restrict
  · filter_upwards with x t _
    convert (hasFDerivAt_gaussianCellWeight a x t).smul_const (B x) using 1
    ext v
    simp [gaussianCellCoefficientDeriv, smul_smul]

/-- An encoder cell of positive volume has a positive normalization at every parameter. -/
theorem gaussianCellPartition_pos (A : Set E) {a : ℝ} (ha : 0 < a)
    (hA : volume A ≠ 0) (θ : E) : 0 < gaussianCellPartition A a θ := by
  have hi := integrable_gaussianCellCoefficient (F := ℝ) A ha θ
    (continuous_const (y := (1 : ℝ))) (by norm_num : 0 ≤ (1 : ℝ)) 0 (fun x => by simp)
  have hweight : Integrable (gaussianCellWeight a θ) (volume.restrict A) := by simpa using hi
  rw [gaussianCellPartition, integral_pos_iff_support_of_nonneg
    (fun x => show 0 ≤ gaussianCellWeight a θ x from (Real.exp_pos _).le) hweight]
  have hs : Function.support (gaussianCellWeight a θ) = univ :=
    eq_univ_of_forall fun x => (Real.exp_pos _).ne'
  rwa [hs, Measure.restrict_apply_univ, pos_iff_ne_zero]

private theorem contDiffNat_gaussianCellIntegral (m : ℕ) (A : Set E) {a : ℝ} (ha : 0 < a) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {B : E → G}, Continuous B → ∀ {C : ℝ}, 0 ≤ C → ∀ k : ℕ,
      (∀ x, ‖B x‖ ≤ C * ‖x‖ ^ k) →
      ContDiff ℝ m (fun t => ∫ x in A, gaussianCellWeight a t x • B x) := by
  induction m with
  | zero =>
    intro G _ _ _ B hB C hC k hgrowth
    exact contDiff_zero.mpr <| continuous_iff_continuousAt.mpr fun t =>
      (hasFDerivAt_gaussianCellIntegral A ha t hB hC k hgrowth).continuousAt
  | succ m ih =>
    intro G _ _ _ B hB C hC k hgrowth
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    exact ⟨_, ih (continuous_gaussianCellCoefficientDeriv hB) hC (k+1)
      (norm_gaussianCellCoefficientDeriv_le k hgrowth),
      fun t => hasFDerivAt_gaussianCellIntegral A ha t hB hC k hgrowth⟩

private theorem contDiff_gaussianCellIntegral (A : Set E) {a : ℝ} (ha : 0 < a)
    {B : E → F} (hB : Continuous B) {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hgrowth : ∀ x, ‖B x‖ ≤ C * ‖x‖ ^ k) :
    ContDiff ℝ ∞ (fun t => ∫ x in A, gaussianCellWeight a t x • B x) :=
  contDiff_infty.mpr fun m => contDiffNat_gaussianCellIntegral m A ha hB hC k hgrowth

theorem integrable_gaussianCellWeight (A : Set E) {a : ℝ} (ha : 0 < a) (θ : E) :
    Integrable (gaussianCellWeight a θ) (volume.restrict A) := by
  simpa using integrable_gaussianCellCoefficient (F := ℝ) A ha θ
    (continuous_const (y := (1 : ℝ))) (by norm_num : 0 ≤ (1 : ℝ)) 0 (fun _ => by simp)

theorem integrable_gaussianCellFirstMoment (A : Set E) {a : ℝ} (ha : 0 < a) (θ : E) :
    Integrable (fun x => gaussianCellWeight a θ x • x) (volume.restrict A) :=
  integrable_gaussianCellCoefficient A ha θ continuous_id (by norm_num : 0 ≤ (1 : ℝ)) 1
    (fun _ => by simp)

/-- The posterior mean is smooth on the entire Euclidean parameter space. -/
theorem contDiff_gaussianCellMean (A : Set E) {a : ℝ} (ha : 0 < a)
    (hA : volume A ≠ 0) :
    ContDiff ℝ ∞ (gaussianCellMean A a : E → E) := by
  have hZ : ContDiff ℝ ∞ (gaussianCellPartition A a) := by
    have h := contDiff_gaussianCellIntegral (F := ℝ) A ha
      (continuous_const (y := (1 : ℝ))) (by norm_num : 0 ≤ (1 : ℝ)) 0 (fun _ => by simp)
    have hf : (fun t => ∫ x in A, gaussianCellWeight a t x • (1 : ℝ)) =
        gaussianCellPartition A a := by ext t; simp [gaussianCellPartition]
    exact hf ▸ h
  have hB : ContDiff ℝ ∞ (gaussianCellFirstMoment A a) :=
    contDiff_gaussianCellIntegral A ha continuous_id (by norm_num : 0 ≤ (1 : ℝ)) 1
      (fun _ => by simp)
  exact (hZ.inv fun t => (gaussianCellPartition_pos A ha hA t).ne').smul hB

/-- The partition derivative is the tilted first moment as a linear functional. -/
theorem hasFDerivAt_gaussianCellPartition (A : Set E) {a : ℝ} (ha : 0 < a)
    (θ : E) :
    HasFDerivAt (gaussianCellPartition A a) (innerSL ℝ (gaussianCellFirstMoment A a θ)) θ := by
  have h := hasFDerivAt_gaussianCellIntegral (F := ℝ) A ha θ
    (continuous_const (y := (1 : ℝ))) (by norm_num : 0 ≤ (1 : ℝ)) 0 (fun x => by simp)
  have hf : (fun t => ∫ x in A, gaussianCellWeight a t x • (1 : ℝ)) =
      gaussianCellPartition A a := by ext t; simp [gaussianCellPartition]
  rw [hf] at h
  convert h using 1
  ext v
  rw [ContinuousLinearMap.integral_apply]
  · rw [innerSL_apply_apply, real_inner_comm, gaussianCellFirstMoment,
      ← innerSL_apply_apply, ← ContinuousLinearMap.integral_comp_comm _
        (integrable_gaussianCellFirstMoment A ha θ)]
    simp only [ContinuousLinearMap.map_smul, innerSL_apply_apply, gaussianCellCoefficientDeriv,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_one]
    congr with x
    rw [real_inner_comm]
  · exact integrable_gaussianCellCoefficient A ha θ
      (continuous_gaussianCellCoefficientDeriv (continuous_const (y := (1 : ℝ))))
      (by norm_num : 0 ≤ (1 : ℝ)) (0+1)
      (norm_gaussianCellCoefficientDeriv_le 0 (fun x => by simp))

/-- The tilted unnormalized second-moment operator. -/
noncomputable def gaussianCellSecondMoment (A : Set E) (a : ℝ) (θ : E) : E →L[ℝ] E :=
  ∫ x in A, gaussianCellWeight a θ x • gaussianCellCoefficientDeriv id x

/-- The covariance under the cell posterior, as a continuous linear operator. -/
noncomputable def gaussianCellCovariance (A : Set E) (a : ℝ) (θ : E) : E →L[ℝ] E :=
  (gaussianCellPartition A a θ)⁻¹ • gaussianCellSecondMoment A a θ -
    (innerSL ℝ (gaussianCellMean A a θ)).smulRight (gaussianCellMean A a θ)

private theorem integrable_gaussianCellSecondMoment (A : Set E) {a : ℝ} (ha : 0 < a) (θ : E) :
    Integrable (fun x => gaussianCellWeight a θ x • gaussianCellCoefficientDeriv id x)
      (volume.restrict A) :=
  integrable_gaussianCellCoefficient A ha θ (continuous_gaussianCellCoefficientDeriv continuous_id)
    (by norm_num : 0 ≤ (1 : ℝ)) (1+1)
    (norm_gaussianCellCoefficientDeriv_le 1 (fun _ => by simp))

/-- Every power of the norm is integrable against the unnormalized tilt on the cell. -/
theorem integrable_gaussianCellWeight_norm_pow (A : Set E) {a : ℝ} (ha : 0 < a) (θ : E)
    (k : ℕ) : Integrable (fun x => gaussianCellWeight a θ x * ‖x‖ ^ k) (volume.restrict A) := by
  simpa only [smul_eq_mul, Pi.pow_apply] using (integrable_gaussianCellCoefficient (F := ℝ) A ha θ
    (continuous_norm.pow k) (by norm_num : 0 ≤ (1 : ℝ)) k (by
      intro x
      simp only [one_mul, Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg x) k), le_refl]))

/-- The Jacobian in natural coordinates is exactly the posterior covariance. -/
theorem hasFDerivAt_gaussianCellMean (A : Set E) {a : ℝ} (ha : 0 < a)
    (hA : volume A ≠ 0) (θ : E) :
    HasFDerivAt (gaussianCellMean A a) (gaussianCellCovariance A a θ) θ := by
  have hB : HasFDerivAt (gaussianCellFirstMoment A a) (gaussianCellSecondMoment A a θ) θ :=
    hasFDerivAt_gaussianCellIntegral A ha θ continuous_id (by norm_num : 0 ≤ (1 : ℝ))
      1 (fun _ => by simp)
  have hZ := hasFDerivAt_gaussianCellPartition A ha θ
  have hp := gaussianCellPartition_pos A ha hA θ
  have hi := (hasFDerivAt_inv hp.ne').comp θ hZ
  convert hi.smul hB using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [gaussianCellCovariance, gaussianCellMean, real_inner_smul_left,
    smul_smul, sub_eq_add_neg, inv_pow]
  module

/-- Pairing the posterior covariance against two vectors gives their centered second moment. -/
theorem gaussianCellCovariance_inner (A : Set E) {a : ℝ} (ha : 0 < a)
    (hA : volume A ≠ 0) (θ u v : E) :
    ⟪u, gaussianCellCovariance A a θ v⟫ =
      (gaussianCellPartition A a θ)⁻¹ * ∫ x in A, gaussianCellWeight a θ x *
        ⟪u, x - gaussianCellMean A a θ⟫ * ⟪v, x - gaussianCellMean A a θ⟫ := by
  let w := gaussianCellWeight a θ
  let Z := gaussianCellPartition A a θ
  let m := gaussianCellMean A a θ
  let k (u : E) (x : E) := ⟪u,x⟫
  have hZ : Z ≠ 0 := (gaussianCellPartition_pos A ha hA θ).ne'
  have hw := integrable_gaussianCellWeight A ha θ
  have hk (u : E) : Integrable (fun x => w x * k u x) (volume.restrict A) := by
    simpa [w, k, ContinuousLinearMap.map_smul, innerSL_apply_apply, smul_eq_mul] using
      (innerSL ℝ u).integrable_comp (integrable_gaussianCellFirstMoment A ha θ)
  have hki (u : E) : (∫ x in A, w x * k u x) = Z * k u m := by
    calc
      _ = ⟪u, gaussianCellFirstMoment A a θ⟫ := by
        simpa [w, k, gaussianCellFirstMoment, ContinuousLinearMap.map_smul, smul_eq_mul] using
          (innerSL ℝ u).integral_comp_comm (integrable_gaussianCellFirstMoment A ha θ)
      _ = _ := by simp [k, m, Z, gaussianCellMean, inner_smul_right, mul_inv_cancel_left₀ hZ]
  have hv := (integrable_gaussianCellSecondMoment A ha θ).apply_continuousLinearMap v
  have hkuv : Integrable (fun x => w x * k u x * k v x) (volume.restrict A) := by
    convert (innerSL ℝ u).integrable_comp hv using 1
    ext x
    simp [w, k, gaussianCellCoefficientDeriv, inner_smul_right, real_inner_comm v x]
    ring
  have hq : ⟪u, gaussianCellSecondMoment A a θ v⟫ = ∫ x in A, w x * k u x * k v x := by
    unfold gaussianCellSecondMoment
    rw [ContinuousLinearMap.integral_apply (integrable_gaussianCellSecondMoment A ha θ)]
    rw [← innerSL_apply_apply, ← ContinuousLinearMap.integral_comp_comm _ hv]
    congr with x
    simp [w, k, gaussianCellCoefficientDeriv, inner_smul_right, real_inner_comm v x]
    ring
  change ⟪u, gaussianCellCovariance A a θ v⟫ = Z⁻¹ * ∫ x in A, w x * k u (x-m) * k v (x-m)
  let f₂ := fun x => w x * k u x * k v x
  let f₁ := fun x => k v m * (w x * k u x)
  let f₁' := fun x => k u m * (w x * k v x)
  let f₀ := fun x => (k u m * k v m) * w x
  have hsplit : (fun x => w x * k u (x-m) * k v (x-m)) = f₂ - f₁ - f₁' + f₀ := by
    ext x
    simp only [f₂, f₁, f₁', f₀, Pi.add_apply, Pi.sub_apply, k, inner_sub_right]
    ring
  have hf₂ : Integrable f₂ (volume.restrict A) := hkuv
  have hf₁ : Integrable f₁ (volume.restrict A) := (hk u).const_mul _
  have hf₁' : Integrable f₁' (volume.restrict A) := (hk v).const_mul _
  have hf₀ : Integrable f₀ (volume.restrict A) := hw.const_mul _
  have hadd := integral_add ((hf₂.sub hf₁).sub hf₁') hf₀
  change integral (volume.restrict A) (f₂ - f₁ - f₁' + f₀) = _ at hadd
  have hsub := integral_sub (hf₂.sub hf₁) hf₁'
  change integral (volume.restrict A) (f₂ - f₁ - f₁') = _ at hsub
  have hsub' := integral_sub hf₂ hf₁
  change integral (volume.restrict A) (f₂ - f₁) = _ at hsub'
  rw [hsplit, hadd, hsub, hsub']
  simp only [f₁, f₁', f₀, integral_const_mul, hki]
  change ⟪u, gaussianCellCovariance A a θ v⟫ =
    Z⁻¹ * ((∫ x in A, w x * k u x * k v x) - k v m * (Z * k u m) -
      k u m * (Z * k v m) + (k u m * k v m) * Z)
  change ⟪u, Z⁻¹ • gaussianCellSecondMoment A a θ v -
      (innerSL ℝ m v) • m⟫ = _
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hq,
    innerSL_apply_apply, real_inner_comm v m]
  change Z⁻¹ * (∫ x in A, w x * k u x * k v x) - k v m * k u m = _
  field_simp [hZ]
  ring

private theorem measure_gaussianHyperplane (u m : E) (hu : u ≠ 0) :
    volume {x : E | ⟪u, x - m⟫ = 0} = 0 := by
  let K := (innerSL ℝ u).toLinearMap.ker
  have hK : K ≠ ⊤ := by
    intro ht
    have hm : u ∈ K := ht ▸ Submodule.mem_top
    exact hu (by simpa [K] using hm)
  rw [show {x : E | ⟪u,x-m⟫ = 0} = (fun x : E => x + (-m)) ⁻¹' (K : Set E) by
    ext x; simp [K, sub_eq_add_neg]]
  rw [measure_preimage_add_right]
  exact addHaar_submodule volume K hK

/-- A posterior on a positive-volume cell has strictly positive variance in every nonzero direction. -/
theorem gaussianCellCovariance_pos (A : Set E) {a : ℝ} (ha : 0 < a)
    (hA : volume A ≠ 0) (θ u : E) (hu : u ≠ 0) :
    0 < ⟪u, gaussianCellCovariance A a θ u⟫ := by
  let m := gaussianCellMean A a θ
  let w := gaussianCellWeight a θ
  let g (x : E) := w x * ⟪u, x - m⟫ * ⟪u, x - m⟫
  let μ : Measure E := volume.restrict A
  rw [gaussianCellCovariance_inner A ha hA]
  refine mul_pos (inv_pos.mpr (gaussianCellPartition_pos A ha hA θ)) ?_
  change 0 < ∫ x, g x ∂μ
  have hw := integrable_gaussianCellWeight A ha θ
  have h1 : Integrable (fun x => w x * ⟪u, x⟫) μ := by
    simpa [w, μ, ContinuousLinearMap.map_smul, innerSL_apply_apply, smul_eq_mul] using
      (innerSL ℝ u).integrable_comp (integrable_gaussianCellFirstMoment A ha θ)
  have h2 : Integrable (fun x => w x * ⟪u, x⟫ * ⟪u, x⟫) μ := by
    convert (innerSL ℝ u).integrable_comp
      ((integrable_gaussianCellSecondMoment A ha θ).apply_continuousLinearMap u) using 1
    ext x
    simp [w, gaussianCellCoefficientDeriv, inner_smul_right, real_inner_comm x u]
    ring
  have hg : Integrable g μ := by
    convert (h2.sub (h1.const_mul (2 * ⟪u,m⟫))).add (hw.const_mul (⟪u,m⟫ ^ 2)) using 1
    ext x
    simp [g, w, inner_sub_right]
    ring
  have hnonneg x : 0 ≤ g x := by
    change 0 ≤ w x * ⟪u, x - m⟫ * ⟪u, x - m⟫
    rw [mul_assoc, ← sq]
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  rw [integral_pos_iff_support_of_nonneg hnonneg hg, pos_iff_ne_zero]
  have hnull : μ (Function.support g)ᶜ = 0 := by
    apply measure_mono_null (t := {x : E | ⟪u,x-m⟫ = 0}) _
      (le_antisymm (le_trans (Measure.restrict_le_self _) (measure_gaussianHyperplane u m hu).le)
        (by positivity))
    intro x hx
    simp only [mem_compl_iff, Function.mem_support, not_ne_iff] at hx
    change w x * ⟪u,x-m⟫ * ⟪u,x-m⟫ = 0 at hx
    change ⟪u,x-m⟫ = 0
    rcases mul_eq_zero.mp hx with h | h
    · exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'
    · exact h
  intro h₀
  have h := measure_union_null h₀ hnull
  rw [union_compl_self] at h
  change (volume.restrict A) univ = 0 at h
  rw [Measure.restrict_apply_univ] at h
  exact hA h

/-- Positive-volume Gaussian cells have globally injective posterior means. -/
theorem gaussianCellMean_injective (A : Set E) {a : ℝ} (ha : 0 < a)
    (hA : volume A ≠ 0) : Function.Injective (gaussianCellMean A a : E → E) := by
  intro θ₁ θ₂ heq
  by_contra hne
  let v := θ₁ - θ₂
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  let path (t : ℝ) := θ₂ + t • v
  let g (t : ℝ) := ⟪v, gaussianCellMean A a (path t)⟫
  have hg (t : ℝ) :
      HasDerivAt g ⟪v, gaussianCellCovariance A a (path t) v⟫ t := by
    have hp : HasDerivAt path v t := by
      simpa [path] using ((hasDerivAt_id t).smul_const v).const_add θ₂
    have hm := (hasFDerivAt_gaussianCellMean A ha hA (path t)).comp_hasDerivAt t hp
    exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hm
  have hmono := strictMono_of_hasDerivAt_pos hg fun t =>
    gaussianCellCovariance_pos A ha hA (path t) v hv
  have hc := hmono (by norm_num : (0 : ℝ) < 1)
  have h0 : path 0 = θ₂ := by simp [path]
  have h1 : path 1 = θ₁ := by simp [path, v, add_comm θ₂]
  change ⟪v, gaussianCellMean A a (path 0)⟫ < ⟪v, gaussianCellMean A a (path 1)⟫ at hc
  rw [h0, h1, heq] at hc
  exact lt_irrefl _ hc

/-- The covariance is symmetric, with its quadratic form given by the posterior variance. -/
theorem gaussianCellCovariance_symmetric (A : Set E) {a : ℝ} (ha : 0 < a)
    (hA : volume A ≠ 0) (θ : E) :
    (gaussianCellCovariance A a θ).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪gaussianCellCovariance A a θ u, v⟫ = ⟪u, gaussianCellCovariance A a θ v⟫
  calc
    _ = ⟪v, gaussianCellCovariance A a θ u⟫ := real_inner_comm _ _
    _ = _ := ?_
  rw [gaussianCellCovariance_inner A ha hA θ v u,
    gaussianCellCovariance_inner A ha hA θ u v]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- Positive-volume cells have positive posterior covariance determinant. -/
theorem gaussianCellCovariance_det_pos (A : Set E) {a : ℝ} (ha : 0 < a)
    (hA : volume A ≠ 0) (θ : E) : 0 < (gaussianCellCovariance A a θ).det := by
  let T := (gaussianCellCovariance A a θ).toLinearMap
  let h := gaussianCellCovariance_symmetric A ha hA θ
  let b := h.eigenvectorBasis rfl
  change 0 < T.det
  rw [h.det_eq_prod_eigenvalues rfl]
  apply Finset.prod_pos
  intro i _
  have hi := gaussianCellCovariance_pos A ha hA θ (b i) (b.toBasis.ne_zero i)
  change 0 < ⟪b i, T (b i)⟫ at hi
  have hTi : T (b i) = h.eigenvalues rfl i • b i := h.apply_eigenvectorBasis rfl i
  rwa [hTi, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one i,
    one_pow, mul_one] at hi

/-- The posterior map at the observed value uses natural parameter (y/v),
where (v) is the Gaussian noise variance. -/
noncomputable def gaussianObservationMean (A : Set E) (v : ℝ) (y : E) : E :=
  gaussianCellMean A ((1+v⁻¹)/2) (v⁻¹ • y)

/-- The derivative with respect to side information is (1/v) times the posterior covariance. -/
theorem hasFDerivAt_gaussianObservationMean (A : Set E) {v : ℝ} (hv : 0 < v)
    (hA : volume A ≠ 0) (y : E) :
    HasFDerivAt (gaussianObservationMean A v)
      (v⁻¹ • gaussianCellCovariance A ((1+v⁻¹)/2) (v⁻¹ • y)) y := by
  have ha : 0 < (1+v⁻¹)/2 := by positivity
  have h := (hasFDerivAt_gaussianCellMean A ha hA (v⁻¹ • y)).comp y
    ((hasFDerivAt_id y).const_smul v⁻¹)
  convert h using 1 <;> try rfl
  ext z
  simp

theorem gaussianObservationMean_injective (A : Set E) {v : ℝ} (hv : 0 < v)
    (hA : volume A ≠ 0) : Function.Injective (gaussianObservationMean A v : E → E) := by
  intro y z heq
  have ha : 0 < (1+v⁻¹)/2 := by positivity
  have h := gaussianCellMean_injective A ha hA heq
  exact (smul_right_injective E (inv_ne_zero hv.ne')) h

theorem gaussianObservationMean_contDiff (A : Set E) {v : ℝ} (hv : 0 < v)
    (hA : volume A ≠ 0) : ContDiff ℝ ∞ (gaussianObservationMean A v : E → E) := by
  have ha : 0 < (1+v⁻¹)/2 := by positivity
  exact (contDiff_gaussianCellMean A ha hA).comp (contDiff_id.const_smul v⁻¹)

/-- The exact Jacobian determinant in the observation parameter. -/
theorem gaussianObservationMean_det (A : Set E) {v : ℝ} (hv : 0 < v)
    (hA : volume A ≠ 0) (y : E) :
    (fderiv ℝ (gaussianObservationMean A v) y).det =
      v⁻¹ ^ Module.finrank ℝ E * (gaussianCellCovariance A ((1+v⁻¹)/2) (v⁻¹ • y)).det := by
  rw [(hasFDerivAt_gaussianObservationMean A hv hA y).fderiv]
  exact LinearMap.det_smul _ _

/-- Completing the square in the standard Gaussian prior times the noise density
leaves exactly the exponential-family weight used in the manuscript. -/
theorem gaussianObservation_likelihood_factor {v : ℝ} (hv : 0 < v) (x y : E) :
    Real.exp (-‖x‖^2 / 2) * Real.exp (-‖y-x‖^2 / (2*v)) =
      Real.exp (-‖y‖^2 / (2*v)) * gaussianCellWeight ((1+v⁻¹)/2) (v⁻¹ • y) x := by
  rw [gaussianCellWeight, ← Real.exp_add, ← Real.exp_add, real_inner_smul_right,
    norm_sub_sq_real]
  rw [real_inner_comm y x]
  congr 1
  field_simp
  ring

/-- The derivative of the cell log-partition has the posterior mean as its gradient. -/
theorem hasFDerivAt_gaussianCellLogPartition (A : Set E) {a : ℝ} (ha : 0 < a)
    (hA : volume A ≠ 0) (θ : E) :
    HasFDerivAt (fun t => Real.log (gaussianCellPartition A a t))
      (innerSL ℝ (gaussianCellMean A a θ)) θ := by
  convert (hasFDerivAt_gaussianCellPartition A ha θ).log
    (gaussianCellPartition_pos A ha hA θ).ne' using 1
  ext w
  simp [gaussianCellMean]

/-- The map from the observation to the posterior mean is a measurable embedding. -/
theorem gaussianObservationMean_embedding (A : Set E) {v : ℝ} (hv : 0 < v)
    (hA : volume A ≠ 0) :
    MeasurableEmbedding (gaussianObservationMean A v : E → E) :=
  (gaussianObservationMean_contDiff A hv hA).continuous.measurableEmbedding
    (gaussianObservationMean_injective A hv hA)

end InfoTheory.PaperProofs.CascadeRateDistortion
