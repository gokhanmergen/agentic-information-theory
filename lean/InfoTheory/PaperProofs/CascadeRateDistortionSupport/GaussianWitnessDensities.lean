import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianWitnessInformation
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianConditionalDensity

/-!
# Conditional densities of the Gaussian test channel

The independent residual laws determine the actual joint distributions
with the observations, so the computed log-density ratios are the
mutual informations of the test channel.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The three Gaussian conditional densities in the two information rates.
Each clause certifies the joint measure relative to the appropriate
conditioning marginal and ordinary Lebesgue measure. -/
theorem cascade_gaussian_witness_densities (n : ℕ) {v D : ℝ}
    (hv : 0 < v) (hD₀ : 0 < D) (hD : D < v/(1+v)) :
    let s := v/(1+v)
    let w := D*s/(s-D)
    let a := (1+v)⁻¹
    let b := s/(s+w)
    let μ := ((gaussianBlock n 1).prod (gaussianBlock n v)).prod (gaussianBlock n w)
    let X := fun z : (Block n × Block n) × Block n => z.1.1
    let Y := fun z : (Block n × Block n) × Block n => z.1.1+z.1.2
    let U := fun z : (Block n × Block n) × Block n => z.1.1+z.2
    let T := fun z => a • Y z + b • (U z-a • Y z)
    CascadeHasConditionalDensity μ Y X (fun y x => gaussianBlockDensity s (x-a • y)) ∧
      CascadeHasConditionalDensity μ (fun z => (U z,Y z)) X
        (fun uy x => gaussianBlockDensity D (x-(a • uy.2 + b • (uy.1-a • uy.2)))) ∧
      CascadeHasConditionalDensity μ (fun z => (X z,Y z)) T
        (fun xy t => gaussianBlockDensity (b^2*w) (t-(a • xy.2 + b • (xy.1-a • xy.2)))) := by
  intro s w a b μ X Y U T
  let E := Block n
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hY : Measurable Y := by unfold Y; fun_prop
  have hU : Measurable U := by unfold U; fun_prop
  have hT : Measurable T := by unfold T; fun_prop
  have hX : Measurable X := measurable_fst.comp measurable_fst
  have hs : 0 < s := by dsimp [s]; positivity
  have hw : 0 < w := (cascade_gaussian_witness_update_algebra hv hD₀ hD).1
  have hb : 0 < b := div_pos hs (add_pos hs hw)
  let Q := fun z => X z-a • Y z
  let Ma : E → E := fun y => a • y
  let Mb : E × E → E := fun o => a • o.2 + b • (o.1-a • o.2)
  have hMa : Measurable Ma := by
    change Measurable (a • (id : E → E))
    exact measurable_id.const_smul a
  have hMb : Measurable Mb := by unfold Mb; fun_prop
  have hQ : Measurable Q := hX.sub (hMa.comp hY)
  have hP : μ.map (fun z => (Q z,Y z)) = (gaussianBlock n s).prod (gaussianBlock n (1+v)) :=
    cascade_gaussian_witness_first_residual hv
  have hQm : μ.map Q = gaussianBlock n s := by
    change μ.map ((Prod.fst : E × E → E) ∘ (fun z => (Q z,Y z))) = _
    rw [← Measure.map_map measurable_fst (hQ.prodMk hY), hP, map_fst_prod, measure_univ, one_smul]
  have hYm : μ.map Y = gaussianBlock n (1+v) := by
    change μ.map ((Prod.snd : E × E → E) ∘ (fun z => (Q z,Y z))) = _
    rw [← Measure.map_map measurable_snd (hQ.prodMk hY), hP, map_snd_prod, measure_univ, one_smul]
  have hQInd : IndepFun Q Y μ :=
    (indepFun_iff_map_prod_eq_prod_map_map hQ.aemeasurable hY.aemeasurable).2 (by rw [hQm,hYm,hP])
  refine ⟨?_, ?_, ?_⟩
  · have hAdd : (fun z => Q z+Ma (Y z)) = X := by
      funext z
      exact sub_add_cancel _ _
    simpa only [hAdd,Ma] using
      cascade_gaussian_conditional_density hY hQ hMa hs hQm hQInd
  · let R := fun z => X z - T z
    obtain ⟨hRm,_,hRi⟩ := cascade_gaussian_witness_marginals n hv hD₀ hD
    have hAdd : (fun z => R z+Mb (U z,Y z)) = X := by
      funext z
      exact sub_add_cancel _ _
    have hR : Measurable R := hX.sub hT
    have h := cascade_gaussian_conditional_density (hU.prodMk hY) hR hMb hD₀ hRm hRi
    rw [hAdd] at h
    exact h
  · let W := fun z : (E × E) × E => b • z.2
    let O := fun z => (X z,Y z)
    let ν := (((gaussianBlock n 1).prod (gaussianBlock n v)).map (fun z => (z.1,z.1+z.2)))
    have hνf : Measurable (fun z : E × E => (z.1,z.1+z.2)) :=
      measurable_fst.prodMk (measurable_fst.add measurable_snd)
    letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
      hνf.aemeasurable).2 inferInstance
    have hW : Measurable W := by
      change Measurable (b • (Prod.snd : (E × E) × E → E))
      exact measurable_snd.const_smul b
    have hO : Measurable O := hX.prodMk hY
    have hJ : μ.map (fun z => (W z,O z)) = (gaussianBlock n (b^2*w)).prod ν :=
      cascade_gaussian_witness_decoder_noise hw.le
    have hWm : μ.map W = gaussianBlock n (b^2*w) := by
      change μ.map ((Prod.fst : E × (E × E) → E) ∘ (fun z => (W z,O z))) = _
      rw [← Measure.map_map measurable_fst (hW.prodMk hO),hJ,map_fst_prod,measure_univ,one_smul]
    have hOm : μ.map O = ν := by
      change μ.map ((Prod.snd : E × (E × E) → E × E) ∘ (fun z => (W z,O z))) = _
      rw [← Measure.map_map measurable_snd (hW.prodMk hO),hJ,map_snd_prod,measure_univ,one_smul]
    have hWi : IndepFun W O μ :=
      (indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hO.aemeasurable).2 (by rw [hWm,hOm,hJ])
    have hAdd : (fun z => W z+Mb (O z)) = T := by
      funext z
      dsimp [W,Mb,O,T,U,X,Y]
      simp only [smul_add,smul_sub]
      abel
    have hVar : 0 < b^2*w := mul_pos (pow_pos hb _) hw
    have h := cascade_gaussian_conditional_density hO hW hMb hVar hWm hWi
    rw [hAdd] at h
    exact h

end InfoTheory.PaperProofs.CascadeRateDistortion
