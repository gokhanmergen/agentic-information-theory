import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ResidualStability
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.PosteriorTaylor

/-!
# Gaussian Hessian comparison and integrated posterior expansion

The covariance of the standard Gaussian makes the independent reference
average of a directional Hessian equal to the posterior Laplacian. The
integrated Taylor expansion uses the same posterior and the exact
`1/(2d)` coefficient in the small-distortion calculation.
-/

open MeasureTheory InformationTheory ProbabilityTheory
open scoped BigOperators ENNReal ContDiff Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

/-- The Gaussian directional Hessian averages to the coordinate Laplacian. -/
theorem integral_gaussian_directionalHessian (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    (∫ z, directionalHessian φ x z ∂(standardGaussianCoordinates d)) = posteriorTestLaplacian φ x := by
  let K (i j : Fin d) := (fderiv ℝ (fderiv ℝ φ) x) (Pi.single i 1) (Pi.single j 1)
  have hm (i : Fin d) : MemLp (fun z : Fin d → ℝ => z i) 2 (standardGaussianCoordinates d) := by
    rw [standardGaussianCoordinates_eq_pi]
    exact (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i)
  have hi (i j : Fin d) : Integrable (fun z : Fin d → ℝ => z i * z j) (standardGaussianCoordinates d) :=
    (hm i).integrable_mul (hm j)
  have ht (i j : Fin d) : Integrable (fun z : Fin d → ℝ => K i j * (z i * z j)) (standardGaussianCoordinates d) :=
    (hi i j).const_mul _
  simp_rw [directionalHessian_eq_sum]
  change (∫ z, ∑ i : Fin d, ∑ j : Fin d, K i j * (z i * z j) ∂(standardGaussianCoordinates d)) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ht i j))]
  simp_rw [integral_finsetSum _ (fun j _ => ht _ j), integral_const_mul,
    standardGaussianCoordinates_covariance]
  simp [posteriorTestLaplacian, K, mul_ite]

/-- The finite-error transfer of the quadratic term in the posterior drift
calculation. Its reference value is the actual posterior Laplacian,
including when the posterior mean is not Gaussian. -/
theorem posterior_hessian_gaussian_comparison {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → Fin d → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hx : ∀ i, MemLp (fun z => X z i) 2 μ)
    (hac : μ.map X ≪ volume) (hp : Integrable (llr (μ.map X) volume) (μ.map X))
    {D : ℝ} (hD : 0 < D) (hdist : Integrable (fun z => squaredError (X z) (Y z)) μ)
    (hbudget : (∫ z, squaredError (X z) (Y z) ∂μ) ≤ D)
    (hinfo : klDiv (μ.map (fun z => (Y z, X z))) ((μ.map Y).prod (μ.map X)) ≠ ⊤)
    (φ : (Fin d → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) {C : ℝ} (hC : 0 ≤ C)
    (hH : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ C) :
    let M := reconstructionPosteriorMean μ X Y
    let Z := normalizedPosteriorResidual μ X Y D
    |(∫ z, directionalHessian φ (M z) (Z z) ∂μ) - (∫ z, posteriorTestLaplacian φ (M z) ∂μ)| ≤
      4 * C * (Real.sqrt (∫ z, squaredError z 0 ^ 2 ∂(standardGaussianCoordinates d)) *
        Real.sqrt (reconstructionInformationGap μ X Y D)) := by
  let M := reconstructionPosteriorMean μ X Y
  let Z := normalizedPosteriorResidual μ X Y D
  let γ := standardGaussianCoordinates d
  let ν := μ.map Y
  obtain ⟨m, hm, hM⟩ := reconstructionPosteriorMean_factors μ X Y
  change M = m ∘ Y at hM
  let f (p : (Fin d → ℝ) × (Fin d → ℝ)) := directionalHessian φ (m p.1) p.2
  have hf : Measurable f := by
    unfold f
    simp_rw [directionalHessian_eq_sum]
    have hCL : Continuous (fderiv ℝ (fderiv ℝ φ)) := (hφ.fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((((hCL.clm_apply continuous_const).clm_apply continuous_const).measurable.comp
        (hm.comp measurable_fst))).mul
        (((measurable_pi_apply i).comp measurable_snd).mul ((measurable_pi_apply j).comp measurable_snd))
  have hfC (p : (Fin d → ℝ) × (Fin d → ℝ)) : |f p| ≤ C * squaredError p.2 0 := by
    have hle := (iteratedFDeriv ℝ 2 φ (m p.1)).le_opNorm (fun _ => p.2)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at hle
    have hcoord : ‖p.2‖ ^ 2 ≤ squaredError p.2 0 := by
      have hs := coordinate_norm_le_sqrt_squaredError p.2
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hs 2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (p.2 i))] at hpow
      simpa [squaredError] using hpow
    exact hle.trans (mul_le_mul (hH _) hcoord (sq_nonneg _) hC)
  have hb := normalizedPosteriorResidual_test_bound hd μ X Y hX hY hx hac hp hD hdist
    hbudget hinfo f hf hC hfC
  change |(∫ z, f (Y z, Z z) ∂μ) - ∫ p, f p ∂(ν.prod γ)| ≤ _ at hb
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hγ : IsProbabilityMeasure γ := by
    change IsProbabilityMeasure (standardGaussianCoordinates d)
    rw [standardGaussianCoordinates_eq_pi]
    infer_instance
  have hwγ : Integrable (fun z => squaredError z 0) γ :=
    memLp_one_iff_integrable.mp ((standardGaussianCoordinates_squaredError_memLp d).mono_exponent (by norm_num))
  have hps : MeasurePreserving Prod.snd (ν.prod γ) γ := measurePreserving_snd
  have hwγ' : Integrable (fun z => squaredError z 0) ((ν.prod γ).map Prod.snd) := by rwa [hps.map_eq]
  have hw : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => squaredError p.2 0) (ν.prod γ) :=
    hwγ'.comp_measurable measurable_snd
  have hInt : Integrable f (ν.prod γ) := (hw.const_mul C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hfC p)
  have htr : (∫ p, f p ∂(ν.prod γ)) = ∫ y, posteriorTestLaplacian φ (m y) ∂ν := by
    rw [integral_prod _ hInt]
    simp_rw [show ∀ y : Fin d → ℝ, (∫ z, f (y, z) ∂γ) = _ from
      fun y => integral_gaussian_directionalHessian φ (m y)]
  have hL : (∫ y, posteriorTestLaplacian φ (m y) ∂ν) = ∫ z, posteriorTestLaplacian φ (M z) ∂μ := by
    rw [hM]
    have hCL : Continuous (fderiv ℝ (fderiv ℝ φ)) := ((hφ.fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp))
    have hmL : Measurable (fun y => posteriorTestLaplacian φ (m y)) := by
      unfold posteriorTestLaplacian
      exact Finset.measurable_sum _ fun i _ =>
        (((hCL.clm_apply continuous_const).clm_apply continuous_const).measurable.comp hm)
    exact integral_map hY.aemeasurable hmL.aestronglyMeasurable
  rw [htr, hL] at hb
  change |(∫ z, directionalHessian φ (M z) (Z z) ∂μ) - (∫ z, posteriorTestLaplacian φ (M z) ∂μ)| ≤ _
  simpa only [f, hM, Function.comp_apply] using hb

set_option maxHeartbeats 650000 in
/-- After integrating the Taylor expansion at the posterior mean, the
linear term vanishes. The quadratic coefficient is exactly `1/(2d)`
after division by `D` and normalization of the residual. -/
theorem posterior_integrated_taylor_expansion {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → Fin d → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hx : ∀ i, MemLp (fun z => X z i) 2 μ)
    {D : ℝ} (hD : 0 < D) (φ : (Fin d → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    let M := reconstructionPosteriorMean μ X Y
    let Z := normalizedPosteriorResidual μ X Y D
    ((∫ z, φ (X z) ∂μ) - ∫ z, φ (M z) ∂μ) / D =
      (∫ z, directionalHessian φ (M z) (Z z) ∂μ) / (2 * (d : ℝ)) +
      (∫ z, posteriorTaylorRemainder φ (M z) (X z - M z) ∂μ) / D := by
  let M := reconstructionPosteriorMean μ X Y
  let v (z : Ω) := X z - M z
  let Z := normalizedPosteriorResidual μ X Y D
  let q (z : Ω) := squaredError (X z) (M z)
  let L (z : Ω) := fderiv ℝ φ (M z) (v z)
  let H (z : Ω) := directionalHessian φ (M z) (v z)
  obtain ⟨m, hm, hM⟩ := reconstructionPosteriorMean_factors μ X Y
  have hMm : Measurable M := by
    change Measurable (reconstructionPosteriorMean μ X Y)
    rw [hM]
    exact hm.comp hY
  have hvm : Measurable v := hX.sub hMm
  have hqi : Integrable q μ := by
    change Integrable (fun z => ∑ i, (X z i-M z i)^2) μ
    exact integrable_finsetSum _ (fun i _ => ((hx i).sub ((hx i).condExp (by norm_num))).integrable_sq)
  have hnorm (z : Ω) : ‖v z‖ ^ 2 ≤ q z := by
    have h := coordinate_norm_le_sqrt_squaredError (v z)
    have hpow := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v z i))] at hpow
    exact hpow
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hPhi {U : Ω → Fin d → ℝ} (hUm : Measurable U) : Integrable (fun z => φ (U z)) μ :=
    (integrable_const B).mono' (hφ.continuous.measurable.comp hUm).aestronglyMeasurable (ae_of_all _ fun z => hB (U z))
  have hDc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨C1,hC1⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hDc
  have hLi : Integrable L μ := by
    have hEV : Continuous (fun p : ((Fin d → ℝ) →L[ℝ] ℝ) × (Fin d → ℝ) => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have hLm : Measurable L := hEV.measurable.comp ((hDc.measurable.comp hMm).prodMk hvm)
    refine ((integrable_const (1 : ℝ)).add hqi |>.const_mul (max C1 0)).mono' hLm.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    refine ((fderiv ℝ φ (M z)).le_opNorm (v z)).trans ?_
    have hv : ‖v z‖ ≤ 1 + q z := by nlinarith [hnorm z, sq_nonneg (‖v z‖ - (1 / 2 : ℝ))]
    exact mul_le_mul ((hC1 _).trans (le_max_left _ _)) hv (norm_nonneg _) (le_max_right _ _)
  have hHc : Continuous (iteratedFDeriv ℝ 2 φ) := hφ.continuous_iteratedFDeriv (by simp)
  obtain ⟨C2,hC2⟩ := (hc.iteratedFDeriv 2).exists_bound_of_continuous hHc
  have hHi : Integrable H μ := by
    have hDD : Continuous (fderiv ℝ (fderiv ℝ φ)) := (hφ.fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)
    have hHm : Measurable H := by
      unfold H directionalHessian
      simp_rw [iteratedFDeriv_two_apply]
      have hEV : Continuous (fun p : (((Fin d → ℝ) →L[ℝ] ((Fin d → ℝ) →L[ℝ] ℝ)) ×
          (Fin d → ℝ)) => p.1 p.2 p.2) :=
        (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
      exact hEV.measurable.comp ((hDD.measurable.comp hMm).prodMk hvm)
    refine (hqi.const_mul (max C2 0)).mono' hHm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have hle := (iteratedFDeriv ℝ 2 φ (M z)).le_opNorm (fun _ => v z)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
    exact hle.trans (mul_le_mul ((hC2 _).trans (le_max_left _ _)) (hnorm z) (sq_nonneg _) (le_max_right _ _))
  have hXv (z : Ω) : M z + v z = X z := by simp [v]
  have hR (z : Ω) : posteriorTaylorRemainder φ (M z) (v z) = φ (X z) - φ (M z) - L z - H z / 2 := by
    unfold posteriorTaylorRemainder
    rw [hXv]
  have hRi : (∫ z, posteriorTaylorRemainder φ (M z) (v z) ∂μ) =
      (∫ z, φ (X z) ∂μ) - (∫ z, φ (M z) ∂μ) - (∫ z, L z ∂μ) - (∫ z, H z ∂μ) / 2 := by
    simp_rw [hR]
    have h₀ : Integrable (fun z => φ (X z) - φ (M z)) μ := (hPhi hX).sub (hPhi hMm)
    have h₁ : Integrable (fun z => φ (X z) - φ (M z) - L z) μ := h₀.sub hLi
    have h₂ := hHi.div_const (2 : ℝ)
    rw [integral_sub h₁ h₂, integral_sub h₀ hLi, integral_sub (hPhi hX) (hPhi hMm), integral_div]
  rw [show (∫ z, L z ∂μ) = 0 from posterior_linear_taylor_integral_zero μ X Y hY hx φ hφ hc, sub_zero] at hRi
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hZH (z : Ω) : directionalHessian φ (M z) (Z z) = (d : ℝ) / D * H z := by
    change (iteratedFDeriv ℝ 2 φ (M z)) (fun _ => Real.sqrt ((d : ℝ) / D) • v z) = _
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) / D)]
    rfl
  have hZi : (∫ z, directionalHessian φ (M z) (Z z) ∂μ) = (d : ℝ) / D * ∫ z, H z ∂μ := by
    simp_rw [hZH, integral_const_mul]
  change ((∫ z, φ (X z) ∂μ) - ∫ z, φ (M z) ∂μ) / D =
    (∫ z, directionalHessian φ (M z) (Z z) ∂μ) / _ +
    (∫ z, posteriorTaylorRemainder φ (M z) (v z) ∂μ) / D
  rw [hRi, hZi]
  field_simp
  ring

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
