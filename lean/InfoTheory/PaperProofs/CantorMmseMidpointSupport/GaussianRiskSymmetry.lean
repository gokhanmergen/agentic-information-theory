import InfoTheory.PaperProofs.CantorMmseMidpointSupport.FiniteGaussianRisk

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I]

omit [Nonempty I] in
private theorem riskDensity_reflect (a w : I → ℝ) (e : I ≃ I)
    (A s y v : ℝ) (ha : ∀ i, a (e i) = A-a i) (hw : ∀ i, w (e i) = w i) :
    finiteGaussianRiskDensity a w s (s*A-y) (A-v) = finiteGaussianRiskDensity a w s y v := by
  unfold finiteGaussianRiskDensity
  refine (Fintype.sum_equiv e _ _ fun i => ?_).symm
  rw [ha, hw]
  have h₁ : (s*A-y-s*(A-a i))^2 = (y - s*a i)^2 := by ring
  have h₂ : (A-a i-(A-v))^2 = (a i-v)^2 := by ring
  rw [h₁, h₂]

/-- If the atoms and masses are invariant under reflection about A/2,
the entire posterior-variance density is symmetric about s*A/2. -/
theorem finiteMMSEIntegrand_reflect (a w : I → ℝ) (e : I ≃ I)
    (A s y : ℝ) (ha : ∀ i, a (e i) = A-a i) (he : ∀ i, w (e i) = w i)
    (hw : ∀ i, 0 < w i) :
    finiteMMSEIntegrand a w s (s*A-y) = finiteMMSEIntegrand a w s y := by
  have hmin (x : ℝ) : finiteMMSEIntegrand a w s (s*A-x) ≤ finiteMMSEIntegrand a w s x := by
    let v := gaussianPosteriorMoment a w s 1 x
    calc
      _ ≤ finiteGaussianRiskDensity a w s (s*A-x) (A-v) :=
        finiteMMSEIntegrand_le_riskDensity a w hw _ _ _
      _ = finiteGaussianRiskDensity a w s x v := riskDensity_reflect a w e A s x v ha he
      _ = _ := by rw [finiteGaussianRiskDensity_eq a w hw]; simp [v]
  exact le_antisymm (hmin y) (by simpa only [sub_sub_cancel] using hmin (s*A-y))

/-- Integrating a symmetric integrable real function over the real line gives
twice its integral up to the center. -/
theorem integral_eq_two_mul_Iic_of_reflect (f : ℝ → ℝ) (hf : Integrable f) (c : ℝ)
    (hs : ∀ y, f (2*c-y) = f y) :
    (∫ y, f y) = 2 * ∫ y in Iic c, f y := by
  have hpre : (fun x : ℝ => 2*c-x) ⁻¹' Ici c = Iic c := by
    ext x
    change c ≤ 2*c-x ↔ x ≤ c
    constructor <;> intro h <;> linarith
  have hright :=
    ((volume : Measure ℝ).measurePreserving_sub_left (2*c)).setIntegral_preimage_emb
      (measurableEmbedding_subLeft (2*c)) f (Ici c)
  rw [hpre] at hright
  simp only [hs] at hright
  have hsplit := integral_add_compl (μ := (volume : Measure ℝ)) (measurableSet_Iic (a := c)) hf
  rw [compl_Iic, ← integral_Ici_eq_integral_Ioi, ← hright] at hsplit
  linarith

/-- The half-line form of the finite Gaussian risk integral. -/
theorem mmse_finiteAtomicLaw_eq_twice_Iic (a p : I → ℝ) (hp : ∀ i, 0 < p i)
    (e : I ≃ I) (A γ : ℝ) (ha : ∀ i, a (e i) = A-a i) (he : ∀ i, p (e i) = p i) :
    mmse (finiteAtomicLaw a p) γ =
      ENNReal.ofReal (2 * ∫ y in Iic (√γ*A/2), finiteMMSEIntegrand a (finiteGaussianWeights p) (√γ) y) := by
  rw [mmse_finiteAtomicLaw_eq_integral a p hp]
  congr 1
  refine integral_eq_two_mul_Iic_of_reflect _ (finiteMMSEIntegrand_integrable a p hp _) _ fun y => ?_
  rw [show 2*(√γ*A/2)-y = √γ*A-y by ring]
  exact finiteMMSEIntegrand_reflect a (finiteGaussianWeights p) e A (√γ) y ha
    (fun i => by simp [finiteGaussianWeights, he i]) (finiteGaussianWeights_pos p hp)

/-- The variance-density bound for any atoms in the interval [0,A]. -/
theorem finiteMMSEIntegrand_le_density_mul (a w : I → ℝ) (hw : ∀ i, 0 < w i)
    (A s y : ℝ) (ha₀ : ∀ i, 0 ≤ a i) (haA : ∀ i, a i ≤ A) :
    finiteMMSEIntegrand a w s y ≤ A^2/4 * gaussianRawMoment a w s 0 y := by
  refine (finiteMMSEIntegrand_le_riskDensity a w hw s y (A/2)).trans ?_
  unfold finiteGaussianRiskDensity gaussianRawMoment
  simp only [pow_zero, mul_one, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm (A^2/4)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i).le (Real.exp_pos _).le)
  nlinarith only [mul_nonneg (ha₀ i) (sub_nonneg.mpr (haA i))]

private theorem gaussianPDFReal_unit (a y : ℝ) :
    gaussianPDFReal a 1 y = (√(2 * Real.pi))⁻¹ * Real.exp (-(y-a)^2/2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]

/-- The standard Gaussian lower tail bound with the factor 1/2. -/
theorem standard_gaussian_pdf_Iic_le (L : ℝ) (hL : 0 ≤ L) :
    (∫ y in Iic (-L), gaussianPDFReal 0 1 y) ≤ Real.exp (-L^2/2) / 2 := by
  let f := gaussianPDFReal 0 1
  have hf : Integrable f := integrable_gaussianPDFReal _ _
  have hsym (y : ℝ) : f (2*0-y) = f y := by
    simp [f, gaussianPDFReal_unit]
  have hfull : (∫ y, f y) = 1 := integral_gaussianPDFReal_eq_one _ one_ne_zero
  have hhalf : (∫ y in Iic 0, f y) = 1/2 := by
    linarith [integral_eq_two_mul_Iic_of_reflect f hf 0 hsym]
  have hpre : (fun y : ℝ => y-L) ⁻¹' Iic (-L) = Iic 0 := by
    ext y
    change y-L ≤ -L ↔ y ≤ 0
    constructor <;> intro h <;> linarith
  have hshift :=
    (measurePreserving_sub_right (volume : Measure ℝ) L).setIntegral_preimage_emb
      (measurableEmbedding_subRight L) f (Iic (-L))
  rw [hpre] at hshift
  change (∫ y in Iic (-L), f y) ≤ _
  rw [← hshift]
  calc
    _ ≤ ∫ y in Iic (0 : ℝ), Real.exp (-L^2/2) * f y := by
      apply setIntegral_mono_on (s := Iic (0 : ℝ))
      · have heq : (fun y => f (y-L)) = gaussianPDFReal L 1 := by
          funext y
          simp [f, gaussianPDFReal_unit]
        rw [heq]
        exact (integrable_gaussianPDFReal _ _).integrableOn
      · exact (hf.const_mul _).integrableOn
      · exact measurableSet_Iic
      · intro y hy
        simp only [f, gaussianPDFReal_unit, sub_zero]
        rw [mul_left_comm (Real.exp (-L^2/2)), ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
        have hy₀ : y ≤ 0 := hy
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg hy₀ hL]
    _ = _ := by rw [integral_const_mul, hhalf]; ring

/-- The omitted left Gaussian tail for any normalized finite input in [0,A]. -/
theorem finiteMMSEIntegrand_Iic_le_gaussian_tail (a p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hp₁ : ∑ i, p i = 1) (A s L : ℝ) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (ha₀ : ∀ i, 0 ≤ a i) (haA : ∀ i, a i ≤ A) :
    (∫ y in Iic (-L), finiteMMSEIntegrand a (finiteGaussianWeights p) s y) ≤
      A^2/4 * (Real.exp (-L^2/2) / 2) := by
  let w := finiteGaussianWeights p
  calc
    _ ≤ ∫ y in Iic (-L), A^2/4 * gaussianPDFReal 0 1 y := by
      apply setIntegral_mono_on (s := Iic (-L))
        (finiteMMSEIntegrand_integrable a p hp s).integrableOn
        ((integrable_gaussianPDFReal _ _).const_mul _).integrableOn measurableSet_Iic
      intro y hy
      refine (finiteMMSEIntegrand_le_density_mul a w (finiteGaussianWeights_pos p hp)
        A s y ha₀ haA).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [gaussianRawMoment, w, pow_zero, mul_one, gaussian_weight_eq_pdf]
      calc
        _ ≤ ∑ i, p i * gaussianPDFReal 0 1 y := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (hp i).le
          simp only [gaussianPDFReal_unit, sub_zero]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
          have hy₀ : y ≤ 0 := (show y ≤ -L from hy).trans (neg_nonpos.mpr hL)
          have ha : 0 ≤ s*a i := mul_nonneg hs (ha₀ i)
          nlinarith only [sq_nonneg (s*a i), mul_nonpos_of_nonpos_of_nonneg hy₀ ha]
        _ = _ := by rw [← Finset.sum_mul, hp₁, one_mul]
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (standard_gaussian_pdf_Iic_le L hL) (by positivity)

end

end InfoTheory.PaperProofs.CantorMmseMidpoint
