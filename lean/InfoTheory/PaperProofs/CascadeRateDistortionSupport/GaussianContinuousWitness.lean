import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianWitnessDensities

/-!
# The continuous Gaussian outer-bound witness

The conditional mean, distortion and two information rates are taken
under the actual independent Gaussian inputs. The measured densities in
the information ratios have already been identified from those laws.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Conditional mutual information in bits per coordinate when the two
conditional densities exist and the log ratio is integrable. The numerator
is the density given both observations. The denominator is the density
given the conditioning observation. -/
noncomputable def cascadeDensityInformation {n : ℕ} {Ω A B : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → Block n) (O : Ω → A) (V : Ω → B)
    (p : A → Block n → ℝ) (q : B → Block n → ℝ) : ℝ :=
  (∫ z, (Real.log (p (O z) (X z))-Real.log (q (V z) (X z))) ∂μ) /
    ((n : ℝ)*Real.log 2)

/-- Part of manuscript Theorem 2 giving the strict interior Gaussian
outer witness. For (n=1) these are the scalar mutual informations and
MSE. The conclusion also identifies the distributions and conditional
densities used to compute the witness's rates. -/
theorem cascade_gaussian_continuous_witness {n : ℕ} (hn : 0 < n) {v D : ℝ}
    (hv : 0 < v) (hD₀ : 0 < D) (hD : D < v/(1+v)) :
    let s := v/(1+v)
    let w := D*s/(s-D)
    let a := (1+v)⁻¹
    let b := s/(s+w)
    let μ := ((gaussianBlock n 1).prod (gaussianBlock n v)).prod (gaussianBlock n w)
    let X := fun z : (Block n × Block n) × Block n => z.1.1
    let Y := fun z : (Block n × Block n) × Block n => z.1.1+z.1.2
    let W := fun z : (Block n × Block n) × Block n => z.2
    let U := fun z => X z+W z
    let T := fun z => a • Y z+b • (U z-a • Y z)
    let P := fun uy : Block n × Block n => fun x =>
      gaussianBlockDensity D (x-(a • uy.2+b • (uy.1-a • uy.2)))
    let Q := fun y : Block n => fun x => gaussianBlockDensity s (x-a • y)
    let P' := fun xy : Block n × Block n => fun t =>
      gaussianBlockDensity (b^2*w) (t-(a • xy.2+b • (xy.1-a • xy.2)))
    let Q' := fun (_ : Unit) t => gaussianBlockDensity (1-D) t
    let O := fun z => (U z,Y z)
    let V := fun z => (X z,Y z)
    μ.map W = gaussianBlock n w ∧ IndepFun W V μ ∧
    μ[X | MeasurableSpace.comap O inferInstance] =ᵐ[μ] T ∧
    (∀ z, T z = D • (w⁻¹ • U z+v⁻¹ • Y z)) ∧
    (∫ z, ‖X z-T z‖^2 ∂μ)/(n : ℝ) = D ∧
    CascadeHasConditionalDensity μ O X P ∧ CascadeHasConditionalDensity μ Y X Q ∧
    CascadeHasConditionalDensity μ V T P' ∧
    μ.map T = volume.withDensity (fun t => ENNReal.ofReal (Q' () t)) ∧
    Integrable (fun z => Real.log (P (O z) (X z))-Real.log (Q (Y z) (X z))) μ ∧
    Integrable (fun z => Real.log (P' (V z) (T z))-Real.log (Q' () (T z))) μ ∧
    cascadeDensityInformation μ X O Y P Q = (1/2 : ℝ)*InfoTheory.log2 (s/D) ∧
    cascadeDensityInformation μ T V (fun _ => ()) P' Q' =
      (1/2 : ℝ)*InfoTheory.log2 ((1-D)/(D*(1-D/s))) := by
  intro s w a b μ X Y W U T P Q P' Q' O V
  let E := Block n
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hY : Measurable Y := by unfold Y; fun_prop
  have hX : Measurable X := measurable_fst.comp measurable_fst
  have hW : Measurable W := measurable_snd
  have hT : Measurable T := by unfold T U X W; fun_prop
  have hV : Measurable V := hX.prodMk hY
  obtain ⟨hw,_,hb,hba,_⟩ := cascade_gaussian_witness_update_algebra hv hD₀ hD
  have hw' : 0 < w := hw
  let V₀ := fun z : E × E => (z.1,z.1+z.2)
  let ν := ((gaussianBlock n 1).prod (gaussianBlock n v)).map V₀
  have hV₀ : Measurable V₀ := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    hV₀.aemeasurable).2 inferInstance
  have hJ : μ.map (fun z => (W z,V z)) = (gaussianBlock n w).prod ν := by
    have h := cascade_gaussian_witness_decoder_noise (n := n) (v := v) (b := 1) hw'.le
    simpa only [one_smul, one_pow, one_mul] using h
  have hWm : μ.map W = gaussianBlock n w := by
    change μ.map ((Prod.fst : E × (E × E) → E) ∘ (fun z => (W z,V z))) = _
    rw [← Measure.map_map measurable_fst (hW.prodMk hV),hJ,map_fst_prod,measure_univ,one_smul]
  have hVm : μ.map V = ν := by
    change μ.map ((Prod.snd : E × (E × E) → E × E) ∘ (fun z => (W z,V z))) = _
    rw [← Measure.map_map measurable_snd (hW.prodMk hV),hJ,map_snd_prod,measure_univ,one_smul]
  have hWi : IndepFun W V μ :=
    (indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hV.aemeasurable).2
      (by rw [hWm,hVm,hJ])
  obtain ⟨hEm,hTm,_⟩ := cascade_gaussian_witness_marginals n hv hD₀ hD
  obtain ⟨hQ,hP,hP'⟩ := cascade_gaussian_witness_densities n hv hD₀ hD
  obtain ⟨hIi,hJi,hI,hJ'⟩ := cascade_gaussian_witness_information_rates hn hv hD₀ hD
  refine ⟨hWm,hWi,cascade_gaussian_witness_conditional_mean n hv hD₀ hD,?_,?_,
    hP,hQ,hP',?_,hIi,?_,hI,?_⟩
  · intro z
    have hb' : b = D/w := hb
    have hA : a-b*a = D/v := by
      rw [← hba]
      ring
    change a • Y z + b • (U z-a • Y z) = D • (w⁻¹ • U z+v⁻¹ • Y z)
    calc
      _ = b • U z + (a-b*a) • Y z := by
        rw [smul_sub, ← mul_smul, sub_smul]
        abel
      _ = _ := by
        rw [hA,hb',smul_add D (w⁻¹ • U z) (v⁻¹ • Y z),← mul_smul,← mul_smul]
        rfl
  · let F : (E × E) × E → E := fun z => X z-T z
    have hF : Measurable F := hX.sub hT
    have hEx : (∫ x : E, ‖x‖^2 ∂(μ.map F)) = ∫ z, ‖X z-T z‖^2 ∂μ :=
      integral_map hF.aemeasurable (continuous_norm.pow 2).aestronglyMeasurable
    have hLaw : μ.map F = gaussianBlock n D := hEm
    rw [← hEx, hLaw, integral_gaussianBlock_norm_sq n hD₀.le]
    have hNr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  · have hD₁ : D < 1 := hD.trans (by rw [div_lt_one (by positivity)]; linarith)
    exact hTm.trans (gaussianBlock_eq_density n (sub_pos.mpr hD₁))
  · have hNoise (z : (E × E) × E) :
        T z-(a • Y z+b • (X z-a • Y z)) = b • z.2 := by
      unfold T U W
      simp only [smul_add,smul_sub]
      abel
    simpa only [P',V,Q',hNoise] using hJi
  · have hNoise (z : (E × E) × E) :
        T z-(a • Y z+b • (X z-a • Y z)) = b • z.2 := by
      unfold T U W
      simp only [smul_add,smul_sub]
      abel
    simpa only [cascadeDensityInformation,P',V,Q',hNoise] using hJ'

end InfoTheory.PaperProofs.CascadeRateDistortion
