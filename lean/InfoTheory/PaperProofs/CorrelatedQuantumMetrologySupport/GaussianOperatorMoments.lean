import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianMoments
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianTangentOperator

/-! Exact Gaussian dilation Gram and connection operators at the operating point. -/

open MeasureTheory ContinuousLinearMap
open scoped BigOperators InnerProduct InnerProductSpace

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {K : Type*} [Fintype K]

variable {S : Type*} [Fintype S]

/-- Multiplication by a diagonal coefficient in the probe basis. -/
def diagonalProbeMultiplier (d : S → ℂ) : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => WithLp.toLp 2 (fun s => d s * v s)
    map_add' := fun v w => by
      apply WithLp.ofLp_injective
      funext s
      exact mul_add (d s) (v s) (w s)
    map_smul' := fun c v => by
      apply WithLp.ofLp_injective
      funext s
      change d s * (c * v s) = c * (d s * v s)
      ring }

@[simp]
theorem diagonalProbeMultiplier_apply (d : S → ℂ) (v : EuclideanSpace ℂ S) (s : S) :
    diagonalProbeMultiplier d v s = d s * v s := rfl

private theorem diagonal_adjoint_comp
    (A B : EuclideanSpace ℂ S →L[ℂ] Lp (EuclideanSpace ℂ S) 2 (volume : Measure (K → ℝ)))
    (a b : (K → ℝ) → S → ℂ) (d : S → ℂ)
    (hA : ∀ v, A v =ᵐ[volume] fun ξ => WithLp.toLp 2 (fun s => a ξ s * v s))
    (hB : ∀ v, B v =ᵐ[volume] fun ξ => WithLp.toLp 2 (fun s => b ξ s * v s))
    (hm : ∀ s, (∫ ξ : K → ℝ, star (a ξ s) * b ξ s) = d s) :
    A† ∘L B = diagonalProbeMultiplier d := by
  classical
  ext v s
  change (((A†) (B v)) s) = d s * v s
  let es : EuclideanSpace ℂ S := EuclideanSpace.single s 1
  have e (z : EuclideanSpace ℂ S) : ⟪es, z⟫_ℂ = z s := by
    simp [es, EuclideanSpace.inner_single_left]
  rw [← e, ContinuousLinearMap.adjoint_inner_right, MeasureTheory.L2.inner_def]
  calc
    _ = ∫ ξ : K → ℝ, (star (a ξ s) * b ξ s) * v s := by
      apply integral_congr_ae
      filter_upwards [hA es, hB v] with ξ ha hb
      rw [ha, hb, PiLp.inner_apply]
      simp only [RCLike.inner_apply', RCLike.star_def]
      rw [Finset.sum_eq_single s]
      · change (star (a ξ s * es s) * (b ξ s * v s)) = _
        simp [es, mul_assoc]
      · intro i _ hi
        change star (a ξ i * es i) * (b ξ i * v i) = 0
        simp [es, hi]
      · simp
    _ = _ := by rw [integral_mul_const, hm]

omit [Fintype K] in
private theorem gaussianGaugeShift_base (τ ω₀ : ℝ) (α : K → ℝ) :
    gaussianGaugeShift τ ω₀ ω₀ α = 0 := by
  funext k
  simp [gaussianGaugeShift]

private def gaugeAmplitudeScore (τ : ℝ) (α ξ : K → ℝ) : ℝ :=
  Real.sqrt τ / 2 * ∑ k, α k * ξ k

omit [Fintype S] in
private theorem gaussianGaugeTangent_base (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ : ℝ) (α ξ : K → ℝ) (s : S) :
    gaugedGaussianTangentEntry h J τ ω₀ ω₀ α ξ s =
      ((gaugeAmplitudeScore τ α ξ : ℂ) - (τ * gaugedSignal h J α s : ℝ) * Complex.I) *
      gaugedGaussianEntry h J τ ω₀ ω₀ α ξ s := by
  simp only [gaugedGaussianTangentEntry, gaussianGaugeShift_base, sub_zero, gaugeAmplitudeScore]

omit [Fintype S] in
private theorem gaussianGaugeEntry_conj_mul_self (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ : ℝ) (α ξ : K → ℝ) (s : S) :
    star (gaugedGaussianEntry h J τ ω₀ ω₀ α ξ s) *
      gaugedGaussianEntry h J τ ω₀ ω₀ α ξ s = (diagonalGaussianDensity ξ : ℂ) := by
  unfold gaugedGaussianEntry
  simp only [gaussianGaugeShift_base, sub_zero]
  rw [Complex.star_def, RCLike.conj_mul, norm_mul, norm_diagonalGaussianUnitaryEntry,
    mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (diagonalGaussianAmplitude_nonneg _)]
  exact (Complex.ofReal_pow _ _).symm.trans
    (congrArg (fun x : ℝ => (x : ℂ)) (diagonalGaussianAmplitude_sq ξ))

omit [Fintype S] in
private theorem gaussianGaugeScore_cross (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ : ℝ) (α ξ : K → ℝ) (s : S) :
    star (gaugedGaussianTangentEntry h J τ ω₀ ω₀ α ξ s) *
      gaugedGaussianEntry h J τ ω₀ ω₀ α ξ s =
      (diagonalGaussianDensity ξ : ℂ) *
        ((gaugeAmplitudeScore τ α ξ : ℂ) + (τ * gaugedSignal h J α s : ℝ) * Complex.I) := by
  rw [gaussianGaugeTangent_base, star_mul, mul_right_comm, gaussianGaugeEntry_conj_mul_self]
  congr 1
  simp only [Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    sub_neg_eq_add]

omit [Fintype S] in
private theorem gaussianGaugeScore_square (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ : ℝ) (α ξ : K → ℝ) (s : S) :
    star (gaugedGaussianTangentEntry h J τ ω₀ ω₀ α ξ s) *
      gaugedGaussianTangentEntry h J τ ω₀ ω₀ α ξ s =
      (diagonalGaussianDensity ξ : ℂ) *
        (↑((gaugeAmplitudeScore τ α ξ)^2 + (τ * gaugedSignal h J α s)^2) : ℂ) := by
  rw [gaussianGaugeTangent_base, star_mul]
  let v := gaugedGaussianEntry h J τ ω₀ ω₀ α ξ s
  let r := gaugeAmplitudeScore τ α ξ
  let u := τ * gaugedSignal h J α s
  change star v * star ((r : ℂ) - (u : ℂ)*Complex.I) *
    (((r : ℂ) - (u : ℂ)*Complex.I)*v) = (diagonalGaussianDensity ξ : ℂ) * ↑(r^2+u^2)
  rw [show star v * star ((r : ℂ) - (u : ℂ)*Complex.I) *
      (((r : ℂ) - (u : ℂ)*Complex.I)*v) =
      (star v*v) * (star ((r : ℂ)-(u : ℂ)*Complex.I)*((r : ℂ)-(u : ℂ)*Complex.I)) by ring]
  rw [gaussianGaugeEntry_conj_mul_self]
  congr 1
  simp only [Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    sub_neg_eq_add, Complex.ofReal_add, Complex.ofReal_pow]
  linear_combination -(u : ℂ)^2 * Complex.I_sq

set_option maxHeartbeats 550000 in
private theorem integral_gaussianGaugeScore_cross (τ : ℝ) (α : K → ℝ) (u : ℝ) :
    (∫ ξ : K → ℝ, (diagonalGaussianDensity ξ : ℂ) *
      ((gaugeAmplitudeScore τ α ξ : ℂ) + (u : ℂ)*Complex.I)) = (u : ℂ)*Complex.I := by
  let c := Real.sqrt τ / 2
  let x (ξ : K → ℝ) := diagonalGaussianDensity ξ * (∑ k, α k * ξ k)
  let f (ξ : K → ℝ) : ℂ := (c * x ξ : ℝ)
  let g (ξ : K → ℝ) : ℂ := (diagonalGaussianDensity ξ : ℂ)*((u : ℂ)*Complex.I)
  have hx : Integrable x volume := integrable_diagonalGaussian_linear α
  have hd : Integrable (diagonalGaussianDensity : (K → ℝ) → ℝ) volume :=
    Integrable.of_integral_ne_zero (by rw [integral_diagonalGaussianDensity]; exact one_ne_zero)
  have hf : Integrable f volume := (hx.const_mul c).ofReal
  have hg : Integrable g volume := hd.ofReal.mul_const ((u : ℂ)*Complex.I)
  have hfi : (∫ ξ : K → ℝ, f ξ) = 0 := by
    simp only [f, integral_complex_ofReal, integral_const_mul]
    have hi : (∫ ξ : K → ℝ, x ξ) = 0 := integral_diagonalGaussian_linear α
    rw [hi, mul_zero, Complex.ofReal_zero]
  have hgi : (∫ ξ : K → ℝ, g ξ) = (u : ℂ)*Complex.I := by
    simp only [g, integral_mul_const, integral_complex_ofReal, integral_diagonalGaussianDensity,
      Complex.ofReal_one, one_mul]
  calc
    _ = ∫ ξ : K → ℝ, f ξ + g ξ := by
      apply integral_congr_ae
      filter_upwards with ξ
      dsimp [f, g, c, x, gaugeAmplitudeScore]
      push_cast
      ring
    _ = _ := by rw [integral_add hf hg, hfi, hgi, zero_add]

private theorem integral_gaussianGaugeScore_square (τ : ℝ) (hτ : 0 ≤ τ) (α : K → ℝ) (u : ℝ) :
    (∫ ξ : K → ℝ, (diagonalGaussianDensity ξ : ℂ) *
      (↑((gaugeAmplitudeScore τ α ξ)^2 + u^2 : ℝ) : ℂ)) =
      (↑(τ/4*(∑ k, (α k)^2) + u^2 : ℝ) : ℂ) := by
  let x (ξ : K → ℝ) := diagonalGaussianDensity ξ * (∑ k, α k * ξ k)^2
  have hx : Integrable x volume := integrable_diagonalGaussian_linear_sq α
  have hd : Integrable (diagonalGaussianDensity : (K → ℝ) → ℝ) volume :=
    Integrable.of_integral_ne_zero (by rw [integral_diagonalGaussianDensity]; exact one_ne_zero)
  have hfun (ξ : K → ℝ) : (diagonalGaussianDensity ξ : ℂ) *
      (↑((gaugeAmplitudeScore τ α ξ)^2 + u^2 : ℝ) : ℂ) =
        (↑(τ/4*x ξ + u^2*diagonalGaussianDensity ξ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    have h : (Real.sqrt τ / 2)^2 = τ/4 := by rw [div_pow, Real.sq_sqrt hτ]; norm_num
    dsimp [gaugeAmplitudeScore, x]
    rw [mul_pow, h]
    ring
  simp_rw [hfun]
  rw [integral_complex_ofReal, integral_add (hx.const_mul _) (hd.const_mul _)]
  simp only [integral_const_mul]
  rw [integral_diagonalGaussian_linear_sq, integral_diagonalGaussianDensity, mul_one]

set_option maxHeartbeats 1400000 in
/-- The exact alpha operator, beta operator and their perpendicular
difference for the Gaussian Stinespring derivative. -/
theorem gaugedGaussian_adjoint_moments (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ : ℝ) (hτ : 0 ≤ τ) (α : K → ℝ)
    (W : EuclideanSpace ℂ S →L[ℂ] Lp (EuclideanSpace ℂ S) 2 (volume : Measure (K → ℝ)))
    (hW : ∀ v, W v =ᵐ[volume] gaugedGaussianTangentVector h J τ ω₀ ω₀ α v) :
    let V := (gaugedGaussianIsometry h J τ ω₀ ω₀ α).toContinuousLinearMap
    let a := τ/4 * ∑ k, (α k)^2
    let b (s : S) := τ * gaugedSignal h J α s
    W† ∘L W = diagonalProbeMultiplier (fun s => (↑(a + (b s)^2) : ℂ)) ∧
      Complex.I • (W† ∘L V) = diagonalProbeMultiplier (fun s => (↑(-b s) : ℂ)) ∧
      W† ∘L W - (Complex.I • (W† ∘L V)) ∘L (Complex.I • (W† ∘L V)) =
        (a : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ S) := by
  dsimp only
  let V := (gaugedGaussianIsometry h J τ ω₀ ω₀ α).toContinuousLinearMap
  let a := τ/4 * ∑ k, (α k)^2
  let b (s : S) := τ * gaugedSignal h J α s
  have hgram : W† ∘L W = diagonalProbeMultiplier (fun s => (↑(a + (b s)^2) : ℂ)) := by
    apply diagonal_adjoint_comp W W (gaugedGaussianTangentEntry h J τ ω₀ ω₀ α)
      (gaugedGaussianTangentEntry h J τ ω₀ ω₀ α) _ hW hW
    intro s
    simp_rw [gaussianGaugeScore_square]
    exact integral_gaussianGaugeScore_square τ hτ α (b s)
  have hcross : W† ∘L V = diagonalProbeMultiplier (fun s => (b s : ℂ) * Complex.I) := by
    apply diagonal_adjoint_comp W V (gaugedGaussianTangentEntry h J τ ω₀ ω₀ α)
      (gaugedGaussianEntry h J τ ω₀ ω₀ α) _ hW (gaugedGaussianIsometry_apply_ae h J τ ω₀ ω₀ α)
    intro s
    simp_rw [gaussianGaugeScore_cross]
    exact integral_gaussianGaugeScore_cross τ α (b s)
  have hβ : Complex.I • (W† ∘L V) = diagonalProbeMultiplier (fun s => (↑(-b s) : ℂ)) := by
    rw [hcross]
    ext v s
    change Complex.I * ((b s : ℂ) * Complex.I * v s) = (↑(-b s) : ℂ) * v s
    push_cast
    linear_combination (b s : ℂ) * v s * Complex.I_sq
  change _ ∧ Complex.I • (W† ∘L V) = _ ∧
    W† ∘L W - (Complex.I • (W† ∘L V)) ∘L (Complex.I • (W† ∘L V)) = _
  refine ⟨hgram, hβ, ?_⟩
  rw [hgram, hβ]
  ext v s
  change (↑(a + (b s)^2) : ℂ) * v s - (↑(-b s) : ℂ) * ((↑(-b s) : ℂ) * v s) =
    (a : ℂ) * v s
  push_cast
  ring


private theorem norm_diagonalProbeMultiplier_le (d : S → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hd : ∀ s, ‖d s‖ ≤ c) : ‖diagonalProbeMultiplier d‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  simp only [EuclideanSpace.norm_sq_eq, diagonalProbeMultiplier_apply, norm_mul, mul_pow]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd s) 2) (sq_nonneg _)

/-- The diagonal spin signal has operator norm equal to the coefficient
`ℓ¹` norm, including the zero-spin case. -/
theorem norm_spinDiagonal_eq_sum_abs (n : ℕ) (a : Fin n → ℝ) :
    ‖diagonalProbeMultiplier (fun s : Fin n → Bool =>
      (↑(∑ i, (if s i then (1 : ℝ) else -1) * a i) : ℂ))‖ = ∑ i, |a i| := by
  classical
  let c := ∑ i, |a i|
  let d (s : Fin n → Bool) : ℂ := ↑(∑ i, (if s i then (1 : ℝ) else -1) * a i)
  change ‖diagonalProbeMultiplier d‖ = c
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => abs_nonneg (a i)
  apply le_antisymm
  · apply norm_diagonalProbeMultiplier_le d c hc
    intro s
    unfold d
    rw [Complex.norm_real, Real.norm_eq_abs]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    cases s i <;> simp
  let s : Fin n → Bool := fun i => decide (0 ≤ a i)
  let v : EuclideanSpace ℂ (Fin n → Bool) := EuclideanSpace.single s 1
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have hd : d s = c := by
    unfold d c
    norm_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 ≤ a i
    · simp [s, hi, abs_of_nonneg hi]
    · simp [s, hi, abs_of_neg (not_le.mp hi)]
  have hval : ‖diagonalProbeMultiplier d v s‖ = c := by
    rw [diagonalProbeMultiplier_apply, hd]
    simp [v, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have h₁ := PiLp.norm_apply_le (diagonalProbeMultiplier d v) s
  have h₂ := (diagonalProbeMultiplier d).le_opNorm v
  rw [hval] at h₁
  rw [hv, mul_one] at h₂
  exact h₁.trans h₂

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
