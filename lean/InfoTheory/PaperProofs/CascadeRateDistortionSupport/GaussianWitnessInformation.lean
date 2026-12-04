import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianWitnessMean

/-!
# Information rates of the actual Gaussian witness

The information densities are the logarithmic ratios of actual Gaussian
conditional densities. Their expectations give the two published rates,
after dividing by the dimension and by the natural logarithm of two.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A random vector with the stated Gaussian block marginal has the given
expected log-density and finite square moment. -/
theorem cascade_gaussian_log_expectation {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (X : Ω → Block n) (hX : Measurable X) {v : ℝ} (hv : 0 < v)
    (hLaw : μ.map X = gaussianBlock n v) :
    Integrable (fun x => Real.log (gaussianBlockDensity v (X x))) μ ∧
      (∫ x, Real.log (gaussianBlockDensity v (X x)) ∂μ) =
        -((n : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1 * v)) := by
  let f := fun x : Block n => Real.log (gaussianBlockDensity v x)
  have hf : Measurable f := (continuous_gaussianBlockDensity v).measurable.log
  have hInt : Integrable f (μ.map X) := by
    rw [hLaw]
    exact integrable_gaussianBlock_log_density n hv
  refine ⟨hInt.comp_measurable hX, ?_⟩
  change (∫ x, f (X x) ∂μ) = _
  rw [← integral_map hX.aemeasurable hf.aestronglyMeasurable,hLaw]
  exact neg_eq_iff_eq_neg.1 (cascade_gaussianBlock_entropy n hv)

/-- The prior residual after observing only the side information is
independent of that observation, under the full three-input law. -/
theorem cascade_gaussian_witness_first_residual {n : ℕ} {v w : ℝ} (hv : 0 < v) :
    let μ := ((gaussianBlock n 1).prod (gaussianBlock n v)).prod (gaussianBlock n w)
    μ.map (fun z => (z.1.1-(1+v)⁻¹ • (z.1.1+z.1.2),z.1.1+z.1.2)) =
        (gaussianBlock n (v/(1+v))).prod (gaussianBlock n (1+v)) := by
  intro μ
  let F : Block n × Block n → Block n × Block n :=
    fun z => (z.1-(1+v)⁻¹ • (z.1+z.2),z.1+z.2)
  have hF : Measurable F := by unfold F; fun_prop
  change μ.map (F ∘ Prod.fst) = _
  rw [← Measure.map_map hF measurable_fst]
  dsimp only [μ]
  rw [map_fst_prod, measure_univ, one_smul]
  have h := cascade_gaussian_general_residual_law n (by norm_num : (0 : ℝ) < 1) hv
  simpa only [one_mul,one_div,F] using h

/-- The conditional reconstruction residual given source and side
information is independent and Gaussian, with the variance from the
scaled auxiliary noise. -/
theorem cascade_gaussian_witness_decoder_noise {n : ℕ} {v w b : ℝ} (hw : 0 ≤ w) :
    let μ := ((gaussianBlock n 1).prod (gaussianBlock n v)).prod (gaussianBlock n w)
    μ.map (fun z => (b • z.2,z.1.1,z.1.1+z.1.2)) =
      (gaussianBlock n (b^2*w)).prod
        (((gaussianBlock n 1).prod (gaussianBlock n v)).map (fun z => (z.1,z.1+z.2))) := by
  intro μ
  let E := Block n
  let L : E → E := fun w₀ => b • w₀
  let F : E × E → E × E := fun z => (z.1,z.1+z.2)
  have hL : Measurable L := by unfold L; fun_prop
  have hF : Measurable F := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hM : Measurable (Prod.map L F) := hL.prodMap hF
  change μ.map (Prod.map L F ∘ Prod.swap) = _
  rw [← Measure.map_map hM measurable_swap, Measure.prod_swap, ← map_prod_map _ _ hL hF,
    cascade_gaussian_block_scale n b hw]

set_option maxHeartbeats 1500000 in
/-- The exact expected logarithmic information-density ratios of the
continuous Gaussian witness, with normalizations in bits per coordinate. -/
theorem cascade_gaussian_witness_information_rates {n : ℕ} (hn : 0 < n)
    {v D : ℝ} (hv : 0 < v) (hD₀ : 0 < D) (hD : D < v/(1+v)) :
    let s := v/(1+v)
    let w := D*s/(s-D)
    let a := (1+v)⁻¹
    let b := s/(s+w)
    let μ := ((gaussianBlock n 1).prod (gaussianBlock n v)).prod (gaussianBlock n w)
    let X := fun z : (Block n × Block n) × Block n => z.1.1
    let Y := fun z : (Block n × Block n) × Block n => z.1.1+z.1.2
    let U := fun z : (Block n × Block n) × Block n => z.1.1+z.2
    let T := fun z => a • Y z + b • (U z-a • Y z)
    let P := fun z => Real.log (gaussianBlockDensity D (X z-T z)) -
      Real.log (gaussianBlockDensity s (X z-a • Y z))
    let B := fun z => Real.log (gaussianBlockDensity (b^2*w) (b • z.2)) -
      Real.log (gaussianBlockDensity (1-D) (T z))
    Integrable P μ ∧ Integrable B μ ∧
      (∫ z, P z ∂μ)/((n : ℝ)*Real.log 2) = (1/2 : ℝ)*InfoTheory.log2 (s/D) ∧
      (∫ z, B z ∂μ)/((n : ℝ)*Real.log 2) =
        (1/2 : ℝ)*InfoTheory.log2 ((1-D)/(D*(1-D/s))) := by
  intro s w a b μ X Y U T P B
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < s := by dsimp [s]; positivity
  have hD₁ : D < 1 := by
    exact hD.trans (by rw [div_lt_one (by positivity)]; linarith)
  obtain ⟨hw,_,hb,_,_⟩ := cascade_gaussian_witness_update_algebra hv hD₀ hD
  have hw' : 0 < w := hw
  have hb' : 0 < b := by dsimp [b]; positivity
  have hVar₀ : 0 < b^2*w := by positivity
  let E := fun z => X z-T z
  let Q := fun z => X z-a • Y z
  let W := fun z : (Block n × Block n) × Block n => b • z.2
  have hY : Measurable Y := by unfold Y; fun_prop
  have hU : Measurable U := by unfold U; fun_prop
  have hT : Measurable T := by unfold T; fun_prop
  have hX : Measurable X := measurable_fst.comp measurable_fst
  have hE : Measurable E := hX.sub hT
  have hQa : Measurable (fun z => a • Y z) := by
    change Measurable (a • Y)
    exact hY.const_smul a
  have hQ : Measurable Q := hX.sub hQa
  have hW : Measurable W := by
    change Measurable (b • (Prod.snd : (Block n × Block n) × Block n → Block n))
    exact measurable_snd.const_smul b
  have hEm : μ.map E = gaussianBlock n D :=
    (cascade_gaussian_witness_marginals n hv hD₀ hD).1
  have hTm : μ.map T = gaussianBlock n (1-D) :=
    (cascade_gaussian_witness_marginals n hv hD₀ hD).2.1
  have hQm : μ.map Q = gaussianBlock n s := by
    have hLaw : μ.map (fun z => (Q z,Y z)) =
        (gaussianBlock n s).prod (gaussianBlock n (1+v)) :=
      cascade_gaussian_witness_first_residual hv
    change μ.map (Prod.fst ∘ (fun z => (Q z,Y z))) = _
    rw [← Measure.map_map measurable_fst (hQ.prodMk hY),hLaw,
      map_fst_prod, measure_univ, one_smul]
  have hWm : μ.map W = gaussianBlock n (b^2*w) := by
    have hLaw := cascade_gaussian_witness_decoder_noise (n := n) (v := v) (b := b) hw'.le
    dsimp only at hLaw
    change μ.map (Prod.fst ∘ (fun z => (W z,X z,Y z))) = _
    let R := ((gaussianBlock n 1).prod (gaussianBlock n v)).map
      (fun z => (z.1,z.1+z.2))
    have hR : Measurable (fun z : Block n × Block n => (z.1,z.1+z.2)) :=
      measurable_fst.prodMk (measurable_fst.add measurable_snd)
    letI : IsProbabilityMeasure R :=
      (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
    change μ.map (fun z => (W z,X z,Y z)) = (gaussianBlock n (b^2*w)).prod R at hLaw
    rw [← Measure.map_map measurable_fst (hW.prodMk (hX.prodMk hY)),hLaw,
      map_fst_prod, measure_univ, one_smul]
  obtain ⟨hEi,hEln⟩ := cascade_gaussian_log_expectation E hE hD₀ hEm
  obtain ⟨hQi,hQln⟩ := cascade_gaussian_log_expectation Q hQ hs hQm
  obtain ⟨hTi,hTln⟩ := cascade_gaussian_log_expectation T hT (sub_pos.mpr hD₁) hTm
  obtain ⟨hWi,hWln⟩ := cascade_gaussian_log_expectation W hW hVar₀ hWm
  refine ⟨hEi.sub hQi,hWi.sub hTi,?_ , ?_⟩
  · unfold P
    rw [integral_sub hEi hQi,hEln,hQln]
    have hC : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    rw [show Real.log (2*Real.pi*Real.exp 1*D) = Real.log (2*Real.pi*Real.exp 1)+Real.log D
        from Real.log_mul hC.ne' hD₀.ne',
      show Real.log (2*Real.pi*Real.exp 1*s) = Real.log (2*Real.pi*Real.exp 1)+Real.log s
        from Real.log_mul hC.ne' hs.ne', InfoTheory.log2, Real.log_div hs.ne' hD₀.ne']
    field_simp [hn'.ne', (Real.log_pos (by norm_num : 1 < (2:ℝ))).ne']
    ring
  · unfold B
    rw [integral_sub hWi hTi,hWln,hTln]
    have hC : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    have hbEq : b = D/w := hb
    have hwLaw : b^2*w = D*(1-D/s) := by
      rw [hbEq, show (D/w)^2*w = D^2/w by field_simp]
      exact (gaussian_witness_variance_algebra hv hD₀ hD).2.2
    rw [show Real.log (2*Real.pi*Real.exp 1*(b^2*w)) =
        Real.log (2*Real.pi*Real.exp 1)+Real.log (b^2*w) from Real.log_mul hC.ne' hVar₀.ne',
      show Real.log (2*Real.pi*Real.exp 1*(1-D)) =
        Real.log (2*Real.pi*Real.exp 1)+Real.log (1-D) from Real.log_mul hC.ne' (sub_pos.mpr hD₁).ne',
      ← hwLaw, InfoTheory.log2, Real.log_div (sub_pos.mpr hD₁).ne' hVar₀.ne']
    field_simp [hn'.ne', (Real.log_pos (by norm_num : 1 < (2:ℝ))).ne']
    ring

end InfoTheory.PaperProofs.CascadeRateDistortion
