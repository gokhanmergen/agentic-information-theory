import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.SobolevScore
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ContDiff ENNReal Topology Convolution

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def smallBump (ι : Type*) (n : ℕ) : ContDiffBump (0 : ι → ℝ) :=
  ⟨1/((n : ℝ)+1), 2*(1/((n : ℝ)+1)), by positivity, by
    have h : 0 < (1 : ℝ)/((n : ℝ)+1) := by positivity
    linarith⟩

/-- A locally integrable density with zero coordinate distributional
derivatives is constant almost everywhere. Smooth compactly supported
mollifiers have zero classical derivatives, and converge almost everywhere. -/
theorem ae_constant_of_zero_weak_gradient (u : (ι → ℝ) → ℝ)
    (hu : LocallyIntegrable u volume)
    (hzero : ∀ i (φ : (ι → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u x * fderiv ℝ φ x (Pi.single i 1)) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume : Measure (ι → ℝ)), u x = c := by
  let E := ι → ℝ
  let η (n : ℕ) := (smallBump ι n).normed (volume : Measure E)
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let A (n : ℕ) := u ⋆[B, (volume : Measure E)] η n
  have hη (n : ℕ) : ContDiff ℝ ∞ (η n) := (smallBump ι n).contDiff_normed
  have hηc (n : ℕ) : HasCompactSupport (η n) := (smallBump ι n).hasCompactSupport_normed
  have hD (n : ℕ) (x : E) := (hηc n).hasFDerivAt_convolution_right B hu
    ((hη n).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) x
  have hcoord (n : ℕ) (x : E) (i : ι) : fderiv ℝ (A n) x (Pi.single i 1) = 0 := by
    let φ : E → ℝ := fun y => η n (x-y)
    have hφ : ContDiff ℝ ∞ φ := (hη n).comp (contDiff_const.sub contDiff_id)
    have hφc : HasCompactSupport φ := (hηc n).comp_homeomorph (Homeomorph.subLeft x)
    have hder (t : E) :
        fderiv ℝ φ t (Pi.single i 1) = -fderiv ℝ (η n) (x-t) (Pi.single i 1) := by
      have h := ((hη n).differentiable (by simp) (x-t)).hasFDerivAt.comp t
        ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))
      change HasFDerivAt φ _ t at h
      rw [h.fderiv]
      simp
    change fderiv ℝ (A n) x (Pi.single i 1) = _
    rw [(hD n x).fderiv, convolution_precompR_apply _ hu ((hηc n).fderiv ℝ)
      ((hη n).continuous_fderiv (by simp)), convolution_def]
    change (∫ t, u t * fderiv ℝ (η n) (x-t) (Pi.single i 1)) = 0
    have h := hzero i φ hφ hφc
    simp only [hder, mul_neg, integral_neg, neg_eq_zero] at h
    exact h
  have hder (n : ℕ) (x : E) : fderiv ℝ (A n) x = 0 := by
    ext v
    have hv : (∑ i : ι, v i • (Pi.single i 1 : E)) = v := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, mul_ite]
    conv_lhs => rw [← hv]
    simp [hcoord]
  have hconst (n : ℕ) (x y : E) : A n x = A n y :=
    is_const_of_fderiv_eq_zero (fun z => (hD n z).differentiableAt) (hder n) x y
  have hb : Tendsto (fun n => (smallBump ι n).rOut) atTop (𝓝 0) := by
    simpa [smallBump] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
  have hr : ∀ᶠ n : ℕ in atTop, (smallBump ι n).rOut ≤ 2*(smallBump ι n).rIn :=
    Eventually.of_forall fun _ => le_rfl
  have hlim : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun n => A n x) atTop (𝓝 (u x)) := by
    have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := smallBump ι) hb hr hu
    filter_upwards [h] with x hx
    apply hx.congr
    intro n
    change (η n ⋆[B, (volume : Measure E)] u) x = (u ⋆[B, (volume : Measure E)] η n) x
    rw [convolution_eq_swap, convolution_def]
    congr 1
    funext t
    exact mul_comm _ _
  obtain ⟨x, hx⟩ := hlim.exists
  refine ⟨u x, hlim.mono fun y hy => ?_⟩
  have hyx : Tendsto (fun n => A n y) atTop (𝓝 (u x)) := hx.congr (fun n => hconst n x y)
  exact tendsto_nhds_unique hy hyx

/-- A probability density whose weak score is the negative gradient of a
smooth potential has the corresponding normalized exponential density.
This conclusion applies across the whole space, including the zero set of
the initial density. -/
theorem density_eq_normalized_exp_of_weak_score (p Q : (ι → ℝ) → ℝ)
    (s : (ι → ℝ) → ι → ℝ)
    (hp : ∀ᵐ x, 0 ≤ p x) (hi : Integrable p) (hnorm : (∫ x, p x) = 1)
    (hQ : ContDiff ℝ ∞ Q)
    (hweak : HasWeakScore (volume.withDensity (fun x => ENNReal.ofReal (p x))) s)
    (hs : ∀ᵐ x ∂volume.withDensity (fun x => ENNReal.ofReal (p x)), ∀ i,
      s x i = -fderiv ℝ Q x (Pi.single i 1)) :
    ∃ c : ℝ, 0 < c ∧ (∀ᵐ x, p x = c*Real.exp (-Q x)) ∧
      c = (∫ x, Real.exp (-Q x))⁻¹ := by
  let E := ι → ℝ
  let w : E → ℝ := fun x => Real.exp (Q x)
  let u : E → ℝ := fun x => p x*w x
  let μ := volume.withDensity (fun x => ENNReal.ofReal (p x))
  have hw : ContDiff ℝ ∞ w := Real.contDiff_exp.comp hQ
  have hu : LocallyIntegrable u := hi.locallyIntegrable.mul_continuous hw.continuous
  have hzero (i : ι) (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsφ : HasCompactSupport φ) :
      (∫ x, u x*fderiv ℝ φ x (Pi.single i 1)) = 0 := by
    let e : E := Pi.single i 1
    let T := fun x => w x*φ x
    let d₁ := fun x => w x*fderiv ℝ φ x e
    let d₂ := fun x => (w x*fderiv ℝ Q x e)*φ x
    have hT : ContDiff ℝ ∞ T := hw.mul hφ
    have hTc : HasCompactSupport T := hsφ.mul_left
    have hwD (x : E) : HasFDerivAt w (w x • fderiv ℝ Q x) x :=
      ((hQ.differentiable (by simp) x).hasFDerivAt).exp
    have hTD (x : E) : fderiv ℝ T x e = d₁ x+d₂ x := by
      have h := (hwD x).mul (hφ.differentiable (by simp) x).hasFDerivAt
      change HasFDerivAt T _ x at h
      rw [h.fderiv]
      simp [d₁,d₂,smul_eq_mul]
      ring
    have hd₁ : Integrable (fun x => p x*d₁ x) := by
      have hc : Continuous d₁ := hw.continuous.mul
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      exact hi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hc
        ((hsφ.fderiv_apply ℝ e).mul_left)
    have hd₂ : Integrable (fun x => p x*d₂ x) := by
      have hc : Continuous d₂ :=
        (hw.continuous.mul ((hQ.continuous_fderiv (by simp)).clm_apply continuous_const)).mul hφ.continuous
      exact hi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hc hsφ.mul_left
    have h := hweak i T hT hTc
    change (∫ x, s x i*T x ∂μ) = -(∫ x, fderiv ℝ T x e ∂μ) at h
    have hx : (∫ x, s x i*T x ∂μ) = ∫ x, -(fderiv ℝ Q x e)*(T x) ∂μ :=
      integral_congr_ae (hs.mono fun x hx => by
        change s x i * T x = _
        rw [hx i])
    rw [hx] at h
    have hd : AEMeasurable (fun x => ENNReal.ofReal (p x)) volume := hi.aemeasurable.ennreal_ofReal
    have hl (f : E → ℝ) : (∫ x, f x ∂μ) = ∫ x, p x*f x := by
      unfold μ
      rw [integral_withDensity_eq_integral_toReal_smul₀ hd
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [hp] with x hpx
      rw [ENNReal.toReal_ofReal hpx, smul_eq_mul]
    rw [hl, hl] at h
    simp_rw [hTD, mul_add] at h
    rw [integral_add hd₁ hd₂] at h
    have hL :
        (∫ x, p x * (-fderiv ℝ Q x e * T x)) = -(∫ x, p x*d₂ x) := by
      rw [← integral_neg]
      congr 1
      funext x
      dsimp [T,d₂]
      ring
    rw [hL] at h
    change (∫ x, (p x*w x)*fderiv ℝ φ x e) = 0
    simpa only [d₁, mul_assoc] using (show (∫ x, p x*d₁ x) = 0 by linarith)
  obtain ⟨c,hc⟩ := ae_constant_of_zero_weak_gradient u hu hzero
  have heq : ∀ᵐ x, p x = c*Real.exp (-Q x) := by
    filter_upwards [hc] with x hx
    change p x*Real.exp (Q x) = c at hx
    rw [Real.exp_neg]
    exact (eq_mul_inv_iff_mul_eq₀ (Real.exp_ne_zero _)).mpr hx
  obtain ⟨x,hx,hpx⟩ := (heq.and hp).exists
  have hc₀ : 0 ≤ c := by
    by_contra! h
    exact (not_lt_of_ge hpx) (hx.symm ▸ mul_neg_of_neg_of_pos h (Real.exp_pos _))
  have hc_ne : c ≠ 0 := by
    intro hz
    have hh := integral_congr_ae heq
    rw [hz] at hh
    simp [hnorm] at hh
  have hc_pos : 0 < c := lt_of_le_of_ne hc₀ (Ne.symm hc_ne)
  refine ⟨c,hc_pos,heq,?_⟩
  have h := integral_congr_ae heq
  rw [hnorm, integral_const_mul] at h
  have hnorm_ne : (∫ x, Real.exp (-Q x)) ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at h
    norm_num at h
  simpa only [one_mul] using (eq_mul_inv_iff_mul_eq₀ hnorm_ne).mpr h.symm


/-- Half the precision quadratic form of a Gaussian centered at (m). -/
def gaussianScorePotential (A : Matrix ι ι ℝ) (m x : ι → ℝ) : ℝ :=
  (1/2) * ∑ j, ∑ k, A j k * ((x j-m j)*(x k-m k))

omit [DecidableEq ι] in
private theorem gaussianScorePotential_contDiff (A : Matrix ι ι ℝ) (m : ι → ℝ) :
    ContDiff ℝ ∞ (gaussianScorePotential A m) := by
  have hc (j : ι) : ContDiff ℝ ∞ (fun x : ι → ℝ => x j-m j) :=
    (contDiff_apply ℝ (fun _ : ι => ℝ) j).sub contDiff_const
  exact contDiff_const.mul (ContDiff.sum fun j _ =>
    ContDiff.sum fun k _ => contDiff_const.mul ((hc j).mul (hc k)))

private theorem gaussianScorePotential_partial (A : Matrix ι ι ℝ)
    (hA : ∀ j k, A j k = A k j) (m x : ι → ℝ) (i : ι) :
    fderiv ℝ (gaussianScorePotential A m) x (Pi.single i 1) =
      precisionApply A (fun y j => y j-m j) i x := by
  have hf (j : ι) := (hasFDerivAt_apply (𝕜 := ℝ) j x).sub_const (m j)
  have hT (j k : ι) := ((hf j).mul (hf k)).const_mul (A j k)
  have hS (j : ι) := HasFDerivAt.sum (u := Finset.univ) fun k _ => hT j k
  have h := (HasFDerivAt.sum (u := Finset.univ) fun j _ => hS j).const_mul (1/2 : ℝ)
  let D (j k : ι) : (ι → ℝ) →L[ℝ] ℝ :=
    A j k • ((x j-m j) • ContinuousLinearMap.proj k +
      (x k-m k) • ContinuousLinearMap.proj j)
  have h' : HasFDerivAt (gaussianScorePotential A m) ((1/2 : ℝ) • ∑ j, ∑ k, D j k) x := by
    change HasFDerivAt (fun y : ι → ℝ => (1/2 : ℝ) *
      ∑ j, ∑ k, A j k * ((y j-m j)*(y k-m k))) _ x
    simpa only [D, Finset.sum_apply, Pi.mul_apply] using h
  rw [h'.fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  unfold precisionApply
  let e : ι → ℝ := Pi.single i 1
  let q (j : ι) := x j-m j
  change (1/2) * (∑ j, ∑ k, A j k * (q j * e k + q k * e j)) = ∑ j, A i j * q j
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h₁ (j : ι) : (∑ k, A j k * (q j * e k)) = A i j * q j := by
    rw [Finset.sum_eq_single i]
    · simp [e, hA j i]
    · intro k _ hki
      simp [e, hki]
    · simp
  have h₂ : (∑ j, ∑ k, A j k * (q k * e j)) = ∑ k, A i k * q k := by
    rw [Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hji
      simp [e, hji]
    · simp
  simp_rw [h₁]
  rw [h₂]
  ring

/-- A linear negative precision score determines the normalized Gaussian
density, including equality across any zero set of the original density. -/
theorem gaussian_density_of_linear_weak_score (A : Matrix ι ι ℝ)
    (hA : ∀ j k, A j k = A k j) (m : ι → ℝ) (p : (ι → ℝ) → ℝ)
    (s : (ι → ℝ) → ι → ℝ)
    (hp : ∀ᵐ x, 0 ≤ p x) (hi : Integrable p) (hnorm : (∫ x, p x) = 1)
    (hweak : HasWeakScore (volume.withDensity (fun x => ENNReal.ofReal (p x))) s)
    (hs : ∀ᵐ x ∂volume.withDensity (fun x => ENNReal.ofReal (p x)), ∀ i,
      s x i = -precisionApply A (fun y j => y j-m j) i x) :
    ∃ c : ℝ, 0 < c ∧ (∀ᵐ x, p x = c*Real.exp (-gaussianScorePotential A m x)) ∧
      c = (∫ x, Real.exp (-gaussianScorePotential A m x))⁻¹ := by
  apply density_eq_normalized_exp_of_weak_score p (gaussianScorePotential A m) s hp hi hnorm
      (gaussianScorePotential_contDiff A m) hweak
  simpa only [gaussianScorePotential_partial A hA m] using hs

/-- Equality in the Fisher trace comparison identifies the density using
the actual centered second moments. This is the Gaussian identification
step in the equality case of Corollary 1, prior to the rate expansion. -/
theorem gaussian_density_of_fisher_trace_equality [Nonempty ι]
    (hApprox : FriedrichsApproximationL2 ι)
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (p : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (hp : ∀ᵐ x, 0 ≤ p x) (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hu : MemLp (fun x => Real.sqrt (p x)) 2) (hg : ∀ i, MemLp (fun x => g x i) 2)
    (hWeak : HasWeakGradient (fun x => Real.sqrt (p x)) g)
    (A C : Matrix ι ι ℝ) (hA : ∀ j k, A j k = A k j) (m : ι → ℝ)
    (hx : ∀ i, MemLp (fun x : ι → ℝ => x i - m i) 2 μ)
    (hcov : ∀ i j, (∫ x, (x i-m i)*(x j-m j) ∂μ) = C i j) (hAC : A * C = 1)
    (heq : A.trace = ∑ i, ∫ x, (2*g x i/Real.sqrt (p x))^2 ∂μ) :
    ∃ c : ℝ, 0 < c ∧ (∀ᵐ x, p x = c*Real.exp (-gaussianScorePotential A m x)) ∧
      c = (∫ x, Real.exp (-gaussianScorePotential A m x))⁻¹ := by
  let s := fun x i => 2*g x i/Real.sqrt (p x)
  have hlinear := (fisher_trace_square_of_sqrt_density hApprox μ p g hp hμ hu hg hWeak A C m
    hx hcov hAC).2.2.mp heq
  rw [hμ] at hlinear
  have hscore : HasWeakScore (volume.withDensity (fun x => ENNReal.ofReal (p x))) s :=
    weak_score_of_sqrt_density hApprox p g hp hu hg hWeak
  have hi : Integrable p := hu.integrable_sq.congr (hp.mono fun x hpx => Real.sq_sqrt hpx)
  have hnorm : (∫ x, p x) = 1 := by
    calc
      _ = ∫ _x, (1 : ℝ) ∂μ := by
        rw [hμ, integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        apply integral_congr_ae
        filter_upwards [hp] with x hpx
        simp [ENNReal.toReal_ofReal hpx, smul_eq_mul]
      _ = 1 := by simp
  exact gaussian_density_of_linear_weak_score A hA m p s hp hi hnorm hscore hlinear

end

end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
