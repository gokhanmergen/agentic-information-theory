import InfoTheory.PaperProofs.CantorMmseMidpointSupport.FiniteCantorLaw
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Faithfulness
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.SingleCrossing

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I]

/-- For two distinct atoms of positive mass, the posterior variance density
is strictly positive at every real observation. -/
theorem finiteMMSEIntegrand_pos (a w : I → ℝ) (hw : ∀ i, 0 < w i)
    (hne : ∃ i j, a i ≠ a j) (s y : ℝ) : 0 < finiteMMSEIntegrand a w s y := by
  classical
  let v := gaussianPosteriorMoment a w s 1 y
  have heq : finiteGaussianRiskDensity a w s y v = finiteMMSEIntegrand a w s y := by
    rw [finiteGaussianRiskDensity_eq a w hw]
    simp [v]
  rw [← heq, finiteGaussianRiskDensity]
  obtain ⟨i,j,hij⟩ := hne
  have hpositive (k : I) (hk : a k ≠ v) :
      0 < (w k * Real.exp (-(y-s*a k)^2/2)) * (a k-v)^2 :=
    mul_pos (mul_pos (hw k) (Real.exp_pos _)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))
  have hnonneg (k : I) :
      0 ≤ (w k * Real.exp (-(y-s*a k)^2/2)) * (a k-v)^2 :=
    mul_nonneg (mul_nonneg (hw k).le (Real.exp_nonneg _)) (sq_nonneg _)
  by_cases hi : a i = v
  · have hj : a j ≠ v := fun he => hij (hi.trans he.symm)
    exact (hpositive j hj).trans_le (Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ j))
  · exact (hpositive i hi).trans_le (Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ i))

/-- The finite-law Gaussian MMSE is positive as soon as the law
contains two distinct atoms of positive mass. -/
theorem mmse_finiteAtomicLaw_pos (a p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hne : ∃ i j, a i ≠ a j) (γ : ℝ) : 0 < mmse (finiteAtomicLaw a p) γ := by
  let w := finiteGaussianWeights p
  have hw := finiteGaussianWeights_pos p hp
  rw [mmse_finiteAtomicLaw_eq_integral a p hp]
  apply ENNReal.ofReal_pos.mpr
  exact integral_pos_of_integrable_nonneg_ne_zero
    (finiteMMSEIntegrand_smooth a w hw _).continuous
    (finiteMMSEIntegrand_integrable a p hp _)
    (fun y => (finiteMMSEIntegrand_pos a w hw hne (√γ) y).le)
    (finiteMMSEIntegrand_pos a w hw hne (√γ) 0).ne'

omit [Nonempty I] in
private theorem finiteAtomicLaw_probability (a p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hp₁ : ∑ i, p i = 1) : IsProbabilityMeasure (finiteAtomicLaw a p) := by
  constructor
  simp only [finiteAtomicLaw, sum_apply,
    smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hp i).le), hp₁, ENNReal.ofReal_one]

/-- The risk of the estimator that divides the observation by its signal
scale is exactly the inverse SNR. -/
theorem inverse_scale_risk (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ : 0 < γ) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - (√γ*p.1+p.2)/√γ)^2)
      ∂(μ.prod (gaussianReal 0 1))) = ENNReal.ofReal γ⁻¹ := by
  have hs : 0 < √γ := Real.sqrt_pos.mpr hγ
  have hpt (p : ℝ × ℝ) : ENNReal.ofReal ((p.1 - (√γ*p.1+p.2)/√γ)^2) =
      ENNReal.ofReal γ⁻¹ * ENNReal.ofReal (p.2^2) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hγ.le)]
    congr 1
    have heq : p.1 - (√γ*p.1+p.2)/√γ = -(p.2/√γ) := by
      field_simp
      ring
    rw [heq, neg_sq, div_pow, Real.sq_sqrt hγ.le]
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  simp [lintegral_sq_gaussianReal]

private theorem gaussianPosteriorMean_le (a w : I → ℝ) (hw : ∀ i, 0 < w i)
    {A : ℝ} (hA : ∀ i, a i ≤ A) (s y : ℝ) :
    gaussianPosteriorMoment a w s 1 y ≤ A := by
  rw [gaussianPosteriorMoment, div_le_iff₀ (gaussianRawMoment_zero_pos a w hw s y)]
  unfold gaussianRawMoment
  simp only [pow_one, pow_zero, mul_one, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm A]
  exact mul_le_mul_of_nonneg_left (hA i) (mul_nonneg (hw i).le (Real.exp_nonneg _))

/-- A finite normalized input law has strictly smaller risk than the
inverse-SNR estimator. Beyond the largest atom the two estimators differ,
and the observation set where this happens has positive measure. -/
theorem mmse_finiteAtomicLaw_lt_inv (a p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hp₁ : ∑ i, p i = 1) {γ : ℝ} (hγ : 0 < γ) :
    mmse (finiteAtomicLaw a p) γ < ENNReal.ofReal γ⁻¹ := by
  classical
  letI := finiteAtomicLaw_probability a p hp hp₁
  let s := √γ
  let w := finiteGaussianWeights p
  let f := finiteMMSEIntegrand a w s
  let g := fun y => finiteGaussianRiskDensity a w s y (y/s)
  let A := (Finset.univ.image a).max' (Finset.univ_nonempty.image a)
  have hA (i : I) : a i ≤ A :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hw := finiteGaussianWeights_pos p hp
  have hs : 0 < s := Real.sqrt_pos.mpr hγ
  have hgMeas : Measurable g := by dsimp only [g, finiteGaussianRiskDensity]; fun_prop
  have hfInt : Integrable f := finiteMMSEIntegrand_integrable a p hp s
  have hle (y : ℝ) : f y ≤ g y := finiteMMSEIntegrand_le_riskDensity a w hw _ _ _
  have hlt (y : ℝ) (hy : y ∈ Ioi (s*A)) : f y < g y := by
    have hv : gaussianPosteriorMoment a w s 1 y < y/s :=
      (gaussianPosteriorMean_le a w hw hA s y).trans_lt ((lt_div_iff₀ hs).mpr (by simpa [mul_comm] using hy))
    dsimp only [g]
    rw [finiteGaussianRiskDensity_eq a w hw]
    exact lt_add_of_pos_right _ (mul_pos (gaussianRawMoment_zero_pos a w hw s y)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hv.ne')))
  have hfin : (∫⁻ y, ENNReal.ofReal (f y)) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfInt
      (Filter.Eventually.of_forall (finiteMMSEIntegrand_nonneg a w hw s))]
    exact ENNReal.ofReal_ne_top
  rw [mmse_finiteAtomicLaw_eq_integral a p hp]
  change ENNReal.ofReal (∫ y, f y) < _
  rw [ofReal_integral_eq_lintegral_ofReal hfInt
    (Filter.Eventually.of_forall (finiteMMSEIntegrand_nonneg a w hw s)),
    ← inverse_scale_risk (finiteAtomicLaw a p) hγ]
  rw [finiteGaussianRisk_lintegral a p hp s (fun y => y/s) (by fun_prop)]
  change (∫⁻ y, ENNReal.ofReal (f y)) < ∫⁻ y, ENNReal.ofReal (g y)
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on
    hgMeas.ennreal_ofReal.aemeasurable hfin
    (Filter.Eventually.of_forall fun y => ENNReal.ofReal_le_ofReal (hle y))
    (s := Ioi (s*A)) (by rw [Real.volume_Ioi]; exact ENNReal.top_ne_zero) ?_
  exact Filter.Eventually.of_forall fun y hy =>
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (finiteMMSEIntegrand_nonneg a w hw s y)).mpr (hlt y hy)

/-- Both strict scaled-risk bounds needed for the scalar interval argument,
for a finite non-degenerate probability law. -/
theorem finiteAtomicLaw_scaled_mmse_mem_Ioo (a p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hp₁ : ∑ i, p i = 1) (hne : ∃ i j, a i ≠ a j) {γ : ℝ} (hγ : 0 < γ) :
    γ * (mmse (finiteAtomicLaw a p) γ).toReal ∈ Ioo (0 : ℝ) 1 := by
  have hu := mmse_finiteAtomicLaw_lt_inv a p hp hp₁ hγ
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu.le
  have hpos := mmse_finiteAtomicLaw_pos a p hp hne γ
  refine ⟨mul_pos hγ (ENNReal.toReal_pos hpos.ne' hfin), ?_⟩
  have hlt := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hu
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hγ.le)] at hlt
  calc
    _ < γ * γ⁻¹ := mul_lt_mul_of_pos_left hlt hγ
    _ = 1 := mul_inv_cancel₀ hγ.ne'

/-- If at least one digit is retained, the all-zero atom and its reflection
are distinct. -/
theorem finiteCantorAtom_exists_ne {M m r : ℕ} (hM : 2 ≤ M) (hmr : 0 < m+r) :
    ∃ a b, finiteCantorAtom M m r a ≠ finiteCantorAtom M m r b := by
  let a : CantorDigitBlocks m r := (fun _ => false, fun _ => false)
  have ha : finiteCantorAtom M m r a = ((M : ℝ)^r)⁻¹ / 2 := by
    unfold finiteCantorAtom
    change (∑ j : Fin m, ((M : ℝ)-1) * 0 * (M : ℝ)^j.val) +
      (∑ i : Fin r, ((M : ℝ)-1) * 0 / (M : ℝ)^(i.val+1)) + ((M : ℝ)^r)⁻¹ / 2 = _
    simp
  have hm : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hp : 1 < (M : ℝ)^(m+r) := one_lt_pow₀ hm hmr.ne'
  have hlt : ((M : ℝ)^r)⁻¹ < (M : ℝ)^m := by
    rw [← one_div]
    apply (div_lt_iff₀ (pow_pos (zero_lt_one.trans hm) r)).mpr
    simpa only [pow_add] using hp
  obtain ⟨e, hrefl, _⟩ := finiteCantorAtom_reflect M m r (by omega)
  refine ⟨a, e a, ?_⟩
  rw [hrefl, ha]
  exact (by linarith : ((M : ℝ)^r)⁻¹ / 2 < (M : ℝ)^m - ((M : ℝ)^r)⁻¹ / 2).ne

/-- For every non-degenerate finite Cantor truncation the single-crossing
interval bound uses only the published crossing premise. -/
theorem finiteCantorLaw_single_crossing_interval {M m r : ℕ} (hM : 2 ≤ M) (hmr : 0 < m+r)
    (hcross : GaussianSingleCrossing (fun γ => (mmse (finiteCantorLaw M m r) γ).toReal))
    {a b γ v : ℝ} (ha : 0 < a) (hγa : a ≤ γ) (hγb : γ ≤ b)
    (hv : 0 < v) (hvvb : v ≤ b * (mmse (finiteCantorLaw M m r) b).toReal) :
    let vb := b * (mmse (finiteCantorLaw M m r) b).toReal
    vb ∈ Ioo (0 : ℝ) 1 ∧
      vb / (vb + b / a * (1 - vb)) ≤ γ * (mmse (finiteCantorLaw M m r) γ).toReal ∧
      v / (v + b / a * (1 - v)) ≤ vb / (vb + b / a * (1 - vb)) :=
  single_crossing_interval_bound hcross
    (fun _ hx => finiteAtomicLaw_scaled_mmse_mem_Ioo
      (finiteCantorAtom M m r) (finiteCantorMass m r) (finiteCantorMass_pos m r)
      (finiteCantorMass_sum m r) (finiteCantorAtom_exists_ne hM hmr) hx)
    ha hγa hγb hv hvvb

end

end InfoTheory.PaperProofs.CantorMmseMidpoint
