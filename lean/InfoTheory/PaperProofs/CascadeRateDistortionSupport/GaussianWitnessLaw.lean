import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianBlockArithmetic
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianMoments
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.Scalar

/-!
# The Gaussian continuous witness under its actual joint law

Two successive Gaussian updates identify three independent blocks: the
observation, the conditional auxiliary, and the final estimation
residual. This is the law of the original source and two independent
Gaussian noises under an explicit linear change of variables.
-/

open MeasureTheory MeasureTheory.Measure

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Exact relations between the recursive Gaussian update and the
manuscript witness with distortion D. -/
theorem cascade_gaussian_witness_update_algebra {v D : ℝ} (hv : 0 < v)
    (hD₀ : 0 < D) (hD : D < v/(1+v)) :
    let s := v/(1+v)
    let w := D*s/(s-D)
    let a := (1+v)⁻¹
    let b := s/(s+w)
    0 < w ∧ s*w/(s+w) = D ∧ b = D/w ∧ (1-b)*a = D/v ∧
      a^2*(1+v) + b^2*(s+w) = 1-D := by
  intro s w a b
  have h1v : 0 < 1+v := by positivity
  have hs : 0 < s := div_pos hv h1v
  have hgap : 0 < s-D := sub_pos.mpr hD
  have hw : 0 < w := (gaussian_witness_variance_algebra hv hD₀ hD).1
  have hsw : 0 < s+w := add_pos hs hw
  have heq : s*w/(s+w) = D := by
    have hn : s*w = D*(s+w) := by
      dsimp only [w]
      field_simp [hgap.ne']
      ring
    exact (div_eq_iff hsw.ne').2 hn
  have hb : b = D/w := by
    change s/(s+w) = D/w
    apply (eq_div_iff hw.ne').2
    rw [div_mul_eq_mul_div, heq]
  have hb' : (1-b)*s = D := by
    change (1-s/(s+w))*s = D
    rw [← heq]
    field_simp [hsw.ne']
    ring
  have ha : a = s/v := by
    dsimp only [a,s]
    field_simp [hv.ne', h1v.ne']
  have has : a+s = 1 := by
    dsimp only [a,s]
    field_simp [h1v.ne']
  refine ⟨hw, heq, hb, ?_, ?_⟩
  · rw [ha, ← mul_div_assoc, hb']
  · have ha2 : a^2*(1+v) = a := by
      dsimp only [a]
      field_simp
    have hb2 : b^2*(s+w) = b*s := by
      dsimp only [b]
      field_simp
    rw [ha2, hb2]
    linarith only [has, show s-b*s = D by rwa [sub_mul, one_mul] at hb']

set_option maxHeartbeats 1400000 in
/-- The actual triple of Gaussian inputs is transported to independent
side information, final residual, and centered auxiliary. -/
theorem cascade_gaussian_witness_triple_law (n : ℕ) {v D : ℝ}
    (hv : 0 < v) (hD₀ : 0 < D) (hD : D < v/(1+v)) :
    let s := v/(1+v)
    let w := D*s/(s-D)
    let a := (1+v)⁻¹
    let b := s/(s+w)
    let μ := ((gaussianBlock n 1).prod (gaussianBlock n v)).prod (gaussianBlock n w)
    μ.map (fun z =>
      let y := z.1.1+z.1.2
      let u := z.1.1+z.2
      let q := u-a • y
      let T := a • y + b • q
      (y, z.1.1-T, q)) =
      (gaussianBlock n (1+v)).prod ((gaussianBlock n D).prod (gaussianBlock n (s+w))) := by
  intro s w a b μ
  let E := Block n
  let r₁ : E × E → E × E := fun z => (z.1-a • (z.1+z.2),z.1+z.2)
  let r₂ : E × E → E × E := fun z => (z.1-b • (z.1+z.2),z.1+z.2)
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨hw,hD',_,_,_⟩ := cascade_gaussian_witness_update_algebra hv hD₀ hD
  have hw' : 0 < w := hw
  have h1 : Measurable r₁ := by unfold r₁; fun_prop
  have h2 : Measurable r₂ := by unfold r₂; fun_prop
  let F₁ := Prod.map r₁ (id : E → E)
  let F₂ := Prod.map (Prod.swap : E × E → E × E) (id : E → E)
  let F₃ : (E × E) × E ≃ᵐ E × E × E := MeasurableEquiv.prodAssoc
  let F₄ := Prod.map (id : E → E) r₂
  have hF₁ : Measurable F₁ := h1.prodMap measurable_id
  have hF₂ : Measurable F₂ := measurable_swap.prodMap measurable_id
  have hF₃ : Measurable F₃ := F₃.measurable
  have hF₄ : Measurable F₄ := measurable_id.prodMap h2
  have h₁ : μ.map F₁ = ((gaussianBlock n s).prod (gaussianBlock n (1+v))).prod (gaussianBlock n w) := by
    rw [show μ = ((gaussianBlock n 1).prod (gaussianBlock n v)).prod (gaussianBlock n w) by rfl]
    change Measure.map (Prod.map r₁ (id : E → E))
      (((gaussianBlock n 1).prod (gaussianBlock n v)).prod (gaussianBlock n w)) = _
    rw [← map_prod_map _ _ h1 measurable_id, Measure.map_id]
    have h := cascade_gaussian_general_residual_law n (by norm_num : (0 : ℝ) < 1) hv
    have hr : (fun z : E × E => (z.1-(1/(1+v)) • (z.1+z.2),z.1+z.2)) = r₁ := by
      simp [r₁,a,one_div]
    rw [hr,one_mul] at h
    rw [h]
  have h₂ : (((gaussianBlock n s).prod (gaussianBlock n (1+v))).prod (gaussianBlock n w)).map F₂ =
      ((gaussianBlock n (1+v)).prod (gaussianBlock n s)).prod (gaussianBlock n w) := by
    change (Measure.map (Prod.map Prod.swap (id : E → E)) _) = _
    rw [← map_prod_map _ _ measurable_swap measurable_id, Measure.map_id, Measure.prod_swap]
  have h₃ : (((gaussianBlock n (1+v)).prod (gaussianBlock n s)).prod (gaussianBlock n w)).map F₃ =
      (gaussianBlock n (1+v)).prod ((gaussianBlock n s).prod (gaussianBlock n w)) :=
    (measurePreserving_prodAssoc _ _ _).map_eq
  have h₄ : ((gaussianBlock n (1+v)).prod ((gaussianBlock n s).prod (gaussianBlock n w))).map F₄ =
      (gaussianBlock n (1+v)).prod ((gaussianBlock n D).prod (gaussianBlock n (s+w))) := by
    change (Measure.map (Prod.map (id : E → E) r₂) _) = _
    rw [← map_prod_map _ _ measurable_id h2, Measure.map_id]
    have h := cascade_gaussian_general_residual_law n hs hw'
    change (((gaussianBlock n s).prod (gaussianBlock n w)).map r₂) = _ at h
    rw [h, show s*w/(s+w)=D from hD']
  have hMap : μ.map (F₄ ∘ (F₃ ∘ (F₂ ∘ F₁))) =
      (gaussianBlock n (1+v)).prod ((gaussianBlock n D).prod (gaussianBlock n (s+w))) := by
    rw [← Measure.map_map hF₄ (hF₃.comp (hF₂.comp hF₁)),
      ← Measure.map_map hF₃ (hF₂.comp hF₁), ← Measure.map_map hF₂ hF₁, h₁,h₂,h₃,h₄]
  have hComp : (fun z : (E × E) × E =>
      let y := z.1.1+z.1.2
      let u := z.1.1+z.2
      let q := u-a • y
      let T := a • y+b • q
      (y,z.1.1-T,q)) = F₄ ∘ (F₃ ∘ (F₂ ∘ F₁)) := by
    funext z
    rcases z with ⟨⟨x,j⟩,k⟩
    dsimp [F₁,F₂,F₃,F₄,r₁,r₂,Prod.map,Prod.swap,MeasurableEquiv.prodAssoc]
    simp only [Equiv.prodAssoc_apply, smul_add, smul_sub]
    congr 2 <;> abel
  rw [hComp]
  exact hMap

end InfoTheory.PaperProofs.CascadeRateDistortion
