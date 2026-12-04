import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ConditionalDistortion
import InfoTheory.Bridge.ContinuousIT
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Information–transport identity for a finite-dimensional coupling

The log density of the joint law relative to the conditioning marginal
and Lebesgue measure integrates to conditional differential entropy. An
explicit affine map in each fibre provides its exact change under centering
and rescaling. Integrating the standard Gaussian log density and using the
posterior distortion decomposition gives Lemma 3 and its transport bound.
-/

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal BigOperators MeasureTheory

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Log density ratios add along a chain of absolutely continuous measures. -/
private theorem llr_chain (μ ν ρ : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    [SigmaFinite ρ] (hμν : μ ≪ ν) (hνρ : ν ≪ ρ) :
    llr μ ρ =ᵐ[μ] llr μ ν + llr ν ρ := by
  have hμρ := hμν.trans hνρ
  filter_upwards [hμρ (Measure.rnDeriv_mul_rnDeriv hμν), Measure.rnDeriv_pos hμν,
    hμν (Measure.rnDeriv_pos hνρ), hμν (Measure.rnDeriv_lt_top μ ν),
    hμρ (Measure.rnDeriv_lt_top ν ρ)] with x hm hp hq hpt hqt
  rw [Pi.add_apply, llr, llr, llr, ← hm, Pi.mul_apply, ENNReal.toReal_mul,
    Real.log_mul (ENNReal.toReal_pos hp.ne' hpt.ne).ne'
      (ENNReal.toReal_pos hq.ne' hqt.ne).ne']

private theorem llr_withDensity (ν : Measure α) [SigmaFinite ν] {f : α → ℝ≥0∞}
    (hf : Measurable f) : llr (ν.withDensity f) ν =ᵐ[ν] (fun x => Real.log (f x).toReal) := by
  filter_upwards [ν.rnDeriv_withDensity hf] with x hx
  rw [llr, hx]

private theorem absoluteContinuous_withDensity_pos (ν : Measure α) {f : α → ℝ≥0∞}
    (hf : Measurable f) (hp : ∀ x, f x ≠ 0) : ν ≪ ν.withDensity f := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hzero
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff hf] at hzero
  have hfalse : ∀ᵐ x ∂ν.restrict s, False := hzero.mono fun x hx => hp x hx
  have hout := (ae_restrict_iff' hs).mp hfalse
  simpa [ae_iff] using hout

/-- Differential entropy measured relative to the chosen reference, whose
mass need not be finite. For conditioning, the reference is
`P_Y ⊗ volume`, and the integral is over the joint law. -/
def entropyRelativeTo (μ ν : Measure α) : ℝ := -(∫ x, llr μ ν x ∂μ)

private theorem llr_map_equiv_ae (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    (e : α ≃ᵐ β) (hμν : μ ≪ ν) :
    (fun x => llr (μ.map e) (ν.map e) (e x)) =ᵐ[μ] llr μ ν := by
  filter_upwards [hμν (e.measurableEmbedding.rnDeriv_map μ ν)] with x hx
  simp only [llr, hx]

/-- A bijective measurable transport of a measure and its reference
preserves the log density ratio almost everywhere. If the reference is
then divided by its positive pushforward mass factor, the conditional
entropy changes by minus the logarithm of that factor. -/
theorem entropyRelativeTo_map_scale (μ ν : Measure α) [IsProbabilityMeasure μ]
    [SigmaFinite ν] (ν' : Measure β) [SigmaFinite ν'] (e : α ≃ᵐ β)
    (hμν : μ ≪ ν) (c : ℝ≥0∞) (hc : c ≠ 0) (hct : c ≠ ∞)
    (he : ν.map e = c • ν') (hint : Integrable (llr μ ν) μ) :
    Integrable (llr (μ.map e) ν') (μ.map e) ∧
      entropyRelativeTo (μ.map e) ν' = entropyRelativeTo μ ν - Real.log c.toReal := by
  have : IsProbabilityMeasure (μ.map e) := (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hμνm : μ.map e ≪ ν.map e := hμν.map e.measurable
  have hμν' : μ.map e ≪ ν' := by
    rw [he] at hμνm
    exact hμνm.trans Measure.smul_absolutelyContinuous
  have h₁ := llr_map_equiv_ae μ ν e hμν
  have h₂ := llr_smul_right hμν' c hc hct
  have h₂' : ∀ᵐ x ∂μ, llr (μ.map e) (c • ν') (e x) =
      llr (μ.map e) ν' (e x) - Real.log c.toReal :=
    (ae_map_iff e.measurable.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))).mp h₂
  have hpoint : (fun x => llr (μ.map e) ν' (e x)) =ᵐ[μ]
      (fun x => llr μ ν x + Real.log c.toReal) := by
    filter_upwards [h₁, h₂'] with x hx hy
    rw [he] at hx
    linarith
  have hi : Integrable (fun x => llr (μ.map e) ν' (e x)) μ :=
    (hint.add (integrable_const _)).congr hpoint.symm
  refine ⟨(e.measurableEmbedding.integrable_map_iff).mpr hi, ?_⟩
  unfold entropyRelativeTo
  rw [e.measurableEmbedding.integral_map, integral_congr_ae hpoint,
    integral_add hint (integrable_const _), integral_const]
  simp [sub_eq_add_neg, add_comm]

section Affine

variable {d : ℕ}

/-- The fibre of the affine change of coordinates leaves the conditioning
variable untouched and maps `x` to `s (x - m(y))`. -/
def conditionalAffineEquiv (m : α → Fin d → ℝ) (hm : Measurable m) {s : ℝ} (hs : s ≠ 0) :
    (α × (Fin d → ℝ)) ≃ᵐ (α × (Fin d → ℝ)) where
  toFun p := (p.1, s • (p.2 - m p.1))
  invFun p := (p.1, s⁻¹ • p.2 + m p.1)
  left_inv p := by
    refine Prod.ext rfl ?_
    dsimp only
    rw [smul_smul, inv_mul_cancel₀ hs, one_smul, sub_add_cancel]
  right_inv p := by
    refine Prod.ext rfl ?_
    dsimp only
    rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hs, one_smul]
  measurable_toFun := by
    change Measurable (fun p : α × (Fin d → ℝ) => (p.1, s • (p.2 - m p.1)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : α × (Fin d → ℝ) => (p.1, s⁻¹ • p.2 + m p.1))
    fun_prop

private theorem map_volume_affine (b : Fin d → ℝ) {s : ℝ} (hs : 0 < s) :
    (volume : Measure (Fin d → ℝ)).map (fun x => s • (x - b)) =
      ENNReal.ofReal (s ^ d)⁻¹ • volume := by
  have hdet : LinearMap.det (s • (1 : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) = s ^ d := by
    rw [LinearMap.det_smul, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, map_one, mul_one]
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi
    (f := s • (1 : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) (hdet ▸ (pow_ne_zero d hs.ne'))
  rw [hdet, abs_of_pos (by positivity)] at hmap
  change (volume : Measure (Fin d → ℝ)).map (fun x => s • x) = _ at hmap
  have hshift : (volume : Measure (Fin d → ℝ)).map (fun x => x - b) = volume := by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right volume (-b)).map_eq
  calc
    _ = ((volume : Measure (Fin d → ℝ)).map (fun x => x - b)).map (fun x => s • x) :=
      (Measure.map_map (by fun_prop : Measurable (fun x : Fin d → ℝ => s • x))
        (by fun_prop : Measurable (fun x : Fin d → ℝ => x - b))).symm
    _ = _ := by rw [hshift,hmap]

private theorem map_prod_volume_conditionalAffine (ν : Measure α) [SigmaFinite ν]
    (m : α → Fin d → ℝ) (hm : Measurable m) {s : ℝ} (hs : 0 < s) :
    (ν.prod volume).map (conditionalAffineEquiv m hm hs.ne') =
      ENNReal.ofReal (s ^ d)⁻¹ • (ν.prod volume) := by
  let e := conditionalAffineEquiv m hm hs.ne'
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  change (∫⁻ p, f p ∂((ν.prod volume).map e)) = _
  rw [lintegral_map hf e.measurable, lintegral_smul_measure]
  change (∫⁻ p, (f ∘ e) p ∂(ν.prod volume)) = _
  rw [lintegral_prod (f ∘ e) (hf.comp e.measurable).aemeasurable,
    lintegral_prod f hf.aemeasurable]
  rw [smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro a
  change (∫⁻ x, f (a, s • (x - m a))) = _
  have hslice : Measurable (fun x : Fin d → ℝ => f (a, x)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_map hslice (by fun_prop : Measurable (fun x : Fin d → ℝ => s • (x - m a))),
    map_volume_affine (m a) hs, lintegral_smul_measure, smul_eq_mul]

/-- Conditional entropy for an affine rescaling with measurable centering
at each value of the conditioning variable. The factor is the exact
Euclidean dimension times the logarithm of the positive scale. -/
theorem conditional_entropy_affine
    (μ : Measure (α × (Fin d → ℝ))) [IsProbabilityMeasure μ]
    (ν : Measure α) [SigmaFinite ν] (m : α → Fin d → ℝ) (hm : Measurable m)
    {s : ℝ} (hs : 0 < s) (hμ : μ ≪ ν.prod volume)
    (hint : Integrable (llr μ (ν.prod volume)) μ) :
    let μ' := μ.map (conditionalAffineEquiv m hm hs.ne')
    Integrable (llr μ' (ν.prod volume)) μ' ∧
      entropyRelativeTo μ' (ν.prod volume) = entropyRelativeTo μ (ν.prod volume) +
        (d : ℝ) * Real.log s := by
  let c := ENNReal.ofReal (s ^ d)⁻¹
  have hc : 0 < (s ^ d)⁻¹ := by positivity
  have h := entropyRelativeTo_map_scale μ (ν.prod volume) (ν.prod volume)
    (conditionalAffineEquiv m hm hs.ne') hμ c (by simpa [c] using hc) (by simp [c])
    (map_prod_volume_conditionalAffine ν m hm hs) hint
  simpa [c, ENNReal.toReal_ofReal hc.le, Real.log_inv, Real.log_pow] using h

/-- The density of the standard Gaussian in `d` Euclidean coordinates. -/
def standardGaussianDensity (d : ℕ) : InfoTheory.Density d :=
  InfoTheory.Bridge.gaussianProductDensity (fun _ => 1) (fun _ => zero_lt_one)

/-- The standard Gaussian law as an independent product of unit Gaussians. -/
def standardGaussianCoordinates (d : ℕ) : Measure (Fin d → ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal ((standardGaussianDensity d).pdf z))

private instance standardGaussianCoordinates.instIsProbabilityMeasure :
    IsProbabilityMeasure (standardGaussianCoordinates d) := by
  constructor
  rw [standardGaussianCoordinates, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (standardGaussianDensity d).integrable
      (ae_of_all _ (standardGaussianDensity d).nonneg), (standardGaussianDensity d).integral_one,
    ENNReal.ofReal_one]

private theorem standardGaussianDensity_pos (z : Fin d → ℝ) :
    0 < (standardGaussianDensity d).pdf z := by
  change 0 < ∏ i : Fin d, InfoTheory.gaussianPdf1D 1 (z i)
  exact Finset.prod_pos fun i _ => InfoTheory.Bridge.gaussianPdf1D_pos zero_lt_one (z i)

/-- The logarithm of the standard Gaussian density in paper coordinates. -/
theorem log_standardGaussianDensity (z : Fin d → ℝ) :
    Real.log ((standardGaussianDensity d).pdf z) =
      -((d : ℝ) / 2) * Real.log (2 * Real.pi) - squaredError z 0 / 2 := by
  change Real.log (∏ i, InfoTheory.gaussianPdf1D 1 (z i)) = _
  rw [Real.log_prod (fun i _ => (InfoTheory.Bridge.gaussianPdf1D_pos zero_lt_one (z i)).ne')]
  simp_rw [InfoTheory.Bridge.log_gaussianPdf1D zero_lt_one, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [squaredError, Pi.zero_apply, sub_zero]
  rw [Finset.sum_div]
  ring

/-- Finite mutual information and finite source entropy give the exact
conditional differential entropy. Here `ν` is the law of the conditioning
variable, `ξ` is the source marginal, and the joint order is `(Y, X)`. -/
theorem mutualInformation_eq_sub_conditional_entropy
    (μ : Measure (α × (Fin d → ℝ))) [IsProbabilityMeasure μ]
    (ν : Measure α) [IsProbabilityMeasure ν] (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ]
    (hξ : μ.map Prod.snd = ξ) (hac : ξ ≪ volume)
    (hfinite : Integrable (llr ξ volume) ξ) (hinfo : klDiv μ (ν.prod ξ) ≠ ∞) :
    μ ≪ ν.prod volume ∧ Integrable (llr μ (ν.prod volume)) μ ∧
      (klDiv μ (ν.prod ξ)).toReal =
        entropyRelativeTo ξ volume - entropyRelativeTo μ (ν.prod volume) := by
  obtain ⟨hiac, hi⟩ := klDiv_ne_top_iff.mp hinfo
  have hp : ν.prod ξ = (ν.prod volume).withDensity (fun p => ξ.rnDeriv volume p.2) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ξ volume hac]
    exact prod_withDensity_right (Measure.measurable_rnDeriv _ _)
  have hpac : ν.prod ξ ≪ ν.prod volume := hp ▸ withDensity_absolutelyContinuous _ _
  have hac' : μ ≪ ν.prod volume := hiac.trans hpac
  have hlog : llr (ν.prod ξ) (ν.prod volume) =ᵐ[μ] (fun p => llr ξ volume p.2) := by
    rw [hp]
    exact hac' (llr_withDensity _ (by fun_prop))
  have hpoint : llr μ (ν.prod volume) =ᵐ[μ]
      (fun p => llr μ (ν.prod ξ) p + llr ξ volume p.2) := by
    filter_upwards [llr_chain μ (ν.prod ξ) (ν.prod volume) hiac hpac, hlog] with p h₁ h₂
    rw [h₁, Pi.add_apply, h₂]
  have hfinite' : Integrable (fun p => llr ξ volume p.2) μ := by
    have hi : Integrable (llr ξ volume) (μ.map Prod.snd) := by rwa [hξ]
    exact hi.comp_measurable measurable_snd
  refine ⟨hac', (hi.add hfinite').congr hpoint.symm, ?_⟩
  unfold entropyRelativeTo
  rw [toReal_klDiv_of_measure_eq hiac (by simp), integral_congr_ae hpoint,
    integral_add hi hfinite', ← integral_map measurable_snd.aemeasurable (by fun_prop), hξ]
  ring

/-- Relative entropy to the independent standard Gaussian reference is
conditional cross-entropy minus conditional differential entropy. The
formula keeps the full squared Euclidean moment and normalization in nats. -/
theorem conditional_gaussian_kl
    (μ : Measure (α × (Fin d → ℝ))) [IsProbabilityMeasure μ]
    (ν : Measure α) [IsProbabilityMeasure ν] (hac : μ ≪ ν.prod volume)
    (hent : Integrable (llr μ (ν.prod volume)) μ)
    (hmom : Integrable (fun p => squaredError p.2 0) μ) :
    klDiv μ (ν.prod (standardGaussianCoordinates d)) ≠ ∞ ∧
      (klDiv μ (ν.prod (standardGaussianCoordinates d))).toReal =
        -entropyRelativeTo μ (ν.prod volume) + (d : ℝ) / 2 * Real.log (2 * Real.pi) +
          (∫ p, squaredError p.2 0 ∂μ) / 2 := by
  let ref := ν.prod (standardGaussianCoordinates d)
  let f (p : α × (Fin d → ℝ)) := ENNReal.ofReal ((standardGaussianDensity d).pdf p.2)
  have hg : Measurable (fun z => ENNReal.ofReal ((standardGaussianDensity d).pdf z)) := by
    apply ENNReal.measurable_ofReal.comp
    change Measurable (fun z : Fin d → ℝ => ∏ i : Fin d, InfoTheory.gaussianPdf1D 1 (z i))
    exact Finset.measurable_prod _ fun i _ => by unfold InfoTheory.gaussianPdf1D; fun_prop
  have hf : Measurable f := hg.comp measurable_snd
  have href : ref = (ν.prod volume).withDensity f := prod_withDensity_right hg
  have hforward : μ ≪ ref := hac.trans (href ▸ absoluteContinuous_withDensity_pos _ hf
    (fun p => (ENNReal.ofReal_pos.mpr (standardGaussianDensity_pos p.2)).ne'))
  have hback : ref ≪ ν.prod volume := href ▸ withDensity_absolutelyContinuous _ _
  have hlog : llr ref (ν.prod volume) =ᵐ[μ]
      (fun p => -((d : ℝ) / 2) * Real.log (2 * Real.pi) - squaredError p.2 0 / 2) := by
    rw [href]
    filter_upwards [hac (llr_withDensity _ hf)] with p hp
    rw [hp, show (f p).toReal = (standardGaussianDensity d).pdf p.2 from
      ENNReal.toReal_ofReal ((standardGaussianDensity d).nonneg p.2), log_standardGaussianDensity]
  have hp : llr μ ref =ᵐ[μ]
      (fun p => llr μ (ν.prod volume) p + ((d : ℝ) / 2 * Real.log (2 * Real.pi) +
        squaredError p.2 0 / 2)) := by
    filter_upwards [llr_chain μ ref (ν.prod volume) hforward hback, hlog] with p h₁ h₂
    rw [Pi.add_apply, h₂] at h₁
    linarith
  have hmom' : Integrable (fun p => squaredError p.2 0 / 2) μ := hmom.div_const 2
  have hplus : Integrable (fun p => (d : ℝ) / 2 * Real.log (2 * Real.pi) +
      squaredError p.2 0 / 2) μ := (integrable_const _).add hmom'
  refine ⟨klDiv_ne_top hforward ((hent.add hplus).congr hp.symm), ?_⟩
  unfold entropyRelativeTo
  rw [toReal_klDiv_of_measure_eq hforward (by simp [ref]), integral_congr_ae hp,
    integral_add hent hplus, integral_add (integrable_const _) hmom', integral_const,
    integral_div]
  simp
  ring

/-- The joint presentation of conditional KL agrees with integrating the
usual conditional-kernel divergence whenever the joint KL is finite. -/
theorem conditional_kl_eq_average
    (μ : Measure (α × (Fin d → ℝ))) [IsProbabilityMeasure μ]
    (γ : Measure (Fin d → ℝ)) [IsProbabilityMeasure γ]
    (hfinite : klDiv μ (μ.fst.prod γ) ≠ ∞) :
    (klDiv μ (μ.fst.prod γ)).toReal =
      ∫ a, (klDiv (μ.condKernel a) γ).toReal ∂μ.fst := by
  let ν := μ.fst
  let κ := μ.condKernel
  let η : Kernel α (Fin d → ℝ) := Kernel.const α γ
  have hj : ν ⊗ₘ κ = μ := μ.disintegrate κ
  have hr : ν ⊗ₘ η = μ.fst.prod γ := Measure.compProd_const
  have hfinite' : klDiv (ν ⊗ₘ κ) (ν ⊗ₘ η) ≠ ∞ := by rwa [hj, hr]
  have hrepl : (klDiv μ (μ.fst.prod γ)).toReal = (klDiv (ν ⊗ₘ κ) (ν ⊗ₘ η)).toReal := by
    rw [hj, hr]
  rw [hrepl]
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hfinite'
  have hend : ∀ᵐ a ∂ν, κ a ≪ η a := hac.kernel_of_compProd
  have hpoint : llr (ν ⊗ₘ κ) (ν ⊗ₘ η) =ᵐ[ν ⊗ₘ κ]
      (fun p => Real.log ((κ.rnDeriv η p.1 p.2).toReal)) := by
    filter_upwards [hac (rnDeriv_measure_compProd_right ν κ η)] with p hp
    rw [llr, hp]
  have hint' := hint.congr hpoint
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hpoint,
    Measure.integral_compProd hint']
  refine integral_congr_ae ?_
  filter_upwards [hend] with a ha
  have hsec : (fun z => Real.log ((κ.rnDeriv η a z).toReal)) =ᵐ[κ a] llr (κ a) (η a) := by
    filter_upwards [ha (Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a))]
      with z hz
    rw [llr, hz]
  rw [integral_congr_ae hsec, ← toReal_klDiv_of_measure_eq ha (by simp)]
  rfl

/-- The source entropy representation coincides with the differential
entropy of an ordinary measurable probability density. -/
theorem entropyRelativeTo_of_density (f : InfoTheory.Density d) (hf : Measurable f.pdf)
    (hF : InfoTheory.HasFiniteDiffEntropy f) :
    let law : Measure (Fin d → ℝ) := volume.withDensity (fun z => ENNReal.ofReal (f.pdf z))
    Integrable (llr law volume) law ∧ entropyRelativeTo law volume = InfoTheory.diffEntropy f := by
  dsimp only
  let g := fun z => ENNReal.ofReal (f.pdf z)
  let law : Measure (Fin d → ℝ) := volume.withDensity g
  have hg : Measurable g := ENNReal.measurable_ofReal.comp hf
  have hgfin : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), g x < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hlaw : law ≪ volume := withDensity_absolutelyContinuous _ _
  have hl : llr law volume =ᵐ[law] (fun x => Real.log (f.pdf x)) := by
    filter_upwards [hlaw (llr_withDensity _ hg)] with x hx
    rw [hx, ENNReal.toReal_ofReal (f.nonneg x)]
  have hform (x : Fin d → ℝ) : (if f.pdf x ≤ 0 then 0 else -f.pdf x * Real.log (f.pdf x)) =
      -(f.pdf x * Real.log (f.pdf x)) := by
    split_ifs with h
    · rw [le_antisymm h (f.nonneg x)]; simp
    · ring
  simp_rw [InfoTheory.HasFiniteDiffEntropy, hform] at hF
  have hInt : Integrable (fun x => Real.log (f.pdf x)) law := by
    rw [show law = volume.withDensity g from rfl, integrable_withDensity_iff hg hgfin]
    convert hF.neg using 1
    funext x
    simp only [g, ENNReal.toReal_ofReal (f.nonneg x), Pi.neg_apply, neg_neg, mul_comm]
  refine ⟨hInt.congr hl.symm, ?_⟩
  rw [entropyRelativeTo, integral_congr_ae hl, show law = volume.withDensity g from rfl,
    integral_withDensity_eq_integral_toReal_smul hg hgfin]
  simp_rw [g, ENNReal.toReal_ofReal (f.nonneg _), smul_eq_mul, InfoTheory.diffEntropy, hform,
    integral_neg]

/-- A finite quadratic reconstruction error transfers source square integrability to the reconstruction. -/
theorem reconstruction_memLp_of_finite_distortion
    (μ : Measure β) (X Y : β → Fin d → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hx : ∀ i, MemLp (fun z => X z i) 2 μ)
    (hdist : Integrable (fun z => squaredError (X z) (Y z)) μ) (i : Fin d) :
    MemLp (fun z => Y z i) 2 μ := by
  have hm : Measurable (fun z => Y z i - X z i) := by fun_prop
  have hsq : Integrable (fun z => (Y z i - X z i)^2) μ := by
    refine hdist.mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← neg_sub, neg_sq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (X z j - Y z j)) (Finset.mem_univ i)
  have hdiff := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hsq
  have h := hdiff.add (hx i)
  convert h using 1
  funext z
  exact (sub_add_cancel (Y z i) (X z i)).symm

/-- A measurable version of the coordinatewise posterior expectation as a function of the reconstruction. -/
theorem reconstructionPosteriorMean_factors (μ : Measure β) (X Y : β → Fin d → ℝ) :
    ∃ m : (Fin d → ℝ) → Fin d → ℝ, Measurable m ∧
      reconstructionPosteriorMean μ X Y = m ∘ Y := by
  have hi (i : Fin d) : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
      (fun z => reconstructionPosteriorMean μ X Y z i) := stronglyMeasurable_condExp
  let M := reconstructionPosteriorMean μ X Y
  have h : Measurable[MeasurableSpace.comap Y inferInstance] M := by
    let : MeasurableSpace β := MeasurableSpace.comap Y inferInstance
    exact measurable_pi_iff.mpr (fun i => (hi i).measurable)
  exact h.exists_eq_measurable_comp

private theorem integrable_posterior_residual_sq (μ : Measure β) [IsProbabilityMeasure μ]
    (X Y : β → Fin d → ℝ) (hx : ∀ i, MemLp (fun z => X z i) 2 μ) (s : ℝ) :
    Integrable (fun z => squaredError (s • (X z - reconstructionPosteriorMean μ X Y z)) 0) μ := by
  unfold squaredError
  apply integrable_finsetSum
  intro i hi
  simpa only [Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, reconstructionPosteriorMean] using
    (((hx i).sub ((hx i).condExp (by norm_num))).const_smul s).integrable_sq

private theorem log_scale_inv {D : ℝ} (hD : 0 < D) (hd : 0 < d) :
    (d : ℝ) * Real.log (Real.sqrt ((d : ℝ) / D)) +
      (d : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1 * D / (d : ℝ)) =
      (d : ℝ) / 2 * Real.log (2 * Real.pi) + (d : ℝ) / 2 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [Real.log_sqrt (by positivity), Real.log_div hd'.ne' hD.ne',
    Real.log_div (by positivity) hd'.ne', Real.log_mul (by positivity) hD.ne',
    Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- The information–transport identity of Lemma 3, with the source's
finite entropy and finite second moment and finite mutual information.
The conditional KL is the divergence of the joint `(Y,Z)` from
`P_Y ⊗ γ_d`. The transport consequence uses the quadratic coupling
of the posterior mean and reconstruction. -/
theorem information_transport_identity {d : ℕ} (hd : 0 < d)
    (μ : Measure β) [IsProbabilityMeasure μ] (X Y : β → Fin d → ℝ)
    (hX : Measurable X) (hY : Measurable Y)
    (hx : ∀ i, MemLp (fun z => X z i) 2 μ)
    (hac : μ.map X ≪ volume) (hp : Integrable (llr (μ.map X) volume) (μ.map X))
    {D : ℝ} (hD : 0 < D) (hdist : Integrable (fun z => squaredError (X z) (Y z)) μ)
    (hbudget : (∫ z, squaredError (X z) (Y z) ∂μ) ≤ D)
    (hinfo : klDiv (μ.map (fun z => (Y z, X z))) ((μ.map Y).prod (μ.map X)) ≠ ∞) :
    let M := reconstructionPosteriorMean μ X Y
    let Z (z : β) := Real.sqrt ((d : ℝ) / D) • (X z - M z)
    let I := (klDiv (μ.map (fun z => (Y z, X z))) ((μ.map Y).prod (μ.map X))).toReal
    let conditionalKL := klDiv (μ.map (fun z => (Y z, Z z)))
      ((μ.map Y).prod (standardGaussianCoordinates d))
    let K := conditionalKL.toReal
    let SLB := entropyRelativeTo (μ.map X) volume -
      (d : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1 * D / (d : ℝ))
    conditionalKL ≠ ∞ ∧
    I - SLB = (d : ℝ) / (2 * D) * (∫ z, squaredError (M z) (Y z) ∂μ) +
      (d : ℝ) / 2 * (1 - (∫ z, squaredError (X z) (Y z) ∂μ) / D) + K ∧
    (d : ℝ) / (2 * D) * (squaredWassersteinCost (μ.map M) (μ.map Y)).toReal + K ≤ I - SLB := by
  let M := reconstructionPosteriorMean μ X Y
  let s := Real.sqrt ((d : ℝ) / D)
  let Z (z : β) := s • (X z - M z)
  let p (z : β) := (Y z, X z)
  let joint := μ.map p
  let ν := μ.map Y
  let ξ := μ.map X
  have hpm : Measurable p := hY.prodMk hX
  have hy := reconstruction_memLp_of_finite_distortion μ X Y hX hY hx hdist
  have : IsProbabilityMeasure joint := (Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ξ := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hξ : joint.map Prod.snd = ξ := Measure.map_map measurable_snd hpm
  obtain ⟨hjbase, hjent, hvent⟩ :=
    mutualInformation_eq_sub_conditional_entropy joint ν ξ hξ hac hp hinfo
  obtain ⟨m, hm, hmcomp⟩ := reconstructionPosteriorMean_factors μ X Y
  have hM : Measurable M := by
    change Measurable (reconstructionPosteriorMean μ X Y)
    rw [hmcomp]
    exact hm.comp hY
  have hZ : Measurable Z := by dsimp only [Z]; fun_prop
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hd' hD)
  let e := conditionalAffineEquiv m hm hs.ne'
  let jZ := joint.map e
  have hZjoint : jZ = μ.map (fun z => (Y z, Z z)) := by
    rw [show jZ = (μ.map p).map e from rfl, Measure.map_map e.measurable hpm]
    congr 1
    funext z
    change (Y z, s • (X z - m (Y z))) = (Y z, Z z)
    simp only [Z, M, hmcomp, Function.comp_apply]
  have : IsProbabilityMeasure jZ := (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hjaff : jZ ≪ ν.prod volume := by
    have hmap := hjbase.map e.measurable
    rw [map_prod_volume_conditionalAffine ν m hm hs] at hmap
    exact hmap.trans Measure.smul_absolutelyContinuous
  obtain ⟨hintZ, hentZ⟩ := conditional_entropy_affine joint ν m hm hs hjbase hjent
  have hcost : Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => squaredError q.2 0) := by
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ => by fun_prop
  have hzm : Integrable (fun q => squaredError q.2 0) jZ := by
    rw [hZjoint, integrable_map_measure hcost.aestronglyMeasurable (hY.prodMk hZ).aemeasurable]
    exact integrable_posterior_residual_sq μ X Y hx s
  obtain ⟨hKLfinite, hKL⟩ := conditional_gaussian_kl jZ ν hjaff hintZ hzm
  have hsm := scaled_reconstruction_residual_moment μ X Y hY hx hy hD
  simp only [Fintype.card_fin] at hsm
  change (∫ z, squaredError (Z z) 0 ∂μ) / 2 = _ at hsm
  change entropyRelativeTo jZ (ν.prod volume) = _ at hentZ
  rw [hentZ, hZjoint, integral_map (hY.prodMk hZ).aemeasurable hcost.aestronglyMeasurable] at hKL
  change _ = -_ + _ + (∫ z, squaredError (Z z) 0 ∂μ) / 2 at hKL
  rw [hsm] at hKL
  have hscale := log_scale_inv hD hd
  have hW := squaredWassersteinCost_le_reconstruction_bias μ X Y hY hx hy
  change (squaredWassersteinCost (μ.map M) (μ.map Y)).toReal ≤ _ at hW
  dsimp only
  change _ ∧ (klDiv joint (ν.prod ξ)).toReal - (entropyRelativeTo ξ volume - _) = _ ∧ _
  rw [hvent]
  have heq : entropyRelativeTo ξ volume - entropyRelativeTo joint (ν.prod volume) -
      (entropyRelativeTo ξ volume -
        (d : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1 * D / (d : ℝ))) =
      (d : ℝ) / (2 * D) * (∫ z, squaredError (M z) (Y z) ∂μ) +
        (d : ℝ) / 2 * (1 - (∫ z, squaredError (X z) (Y z) ∂μ) / D) +
        (klDiv (μ.map (fun z => (Y z, Z z))) (ν.prod (standardGaussianCoordinates d))).toReal := by
    rw [hKL]
    dsimp only [s]
    linarith [hscale, show (d : ℝ) / (2 * D) * (∫ z, squaredError (X z) (Y z) ∂μ) =
        (d : ℝ) / 2 * ((∫ z, squaredError (X z) (Y z) ∂μ) / D) by ring]
  rw [hZjoint] at hKLfinite
  refine ⟨hKLfinite, heq, ?_⟩
  rw [heq]
  have hslack : 0 ≤ (d : ℝ) / 2 * (1 - (∫ z, squaredError (X z) (Y z) ∂μ) / D) := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hD).mpr hbudget))
  have hterm := (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ (d : ℝ) / (2 * D))).trans
    (le_add_of_nonneg_right hslack)
  exact add_le_add_left hterm _

end Affine
end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
