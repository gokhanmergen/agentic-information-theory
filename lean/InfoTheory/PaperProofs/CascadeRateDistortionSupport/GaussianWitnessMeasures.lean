import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianWitnessLaw
import Mathlib.Probability.ConditionalExpectation

/-!
# Marginal and conditional Gaussian witness laws

The final residual is independent of the two observed quantities. The
actual posterior mean therefore has the claimed Gaussian marginal and
the actual reconstruction residual has variance D.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem gaussian_map_separate_observation {n : ℕ} (u s v : ℝ) :
    ((gaussianBlock n u).prod ((gaussianBlock n s).prod (gaussianBlock n v))).map
      (fun z => (z.2.1, z.1, z.2.2)) =
        (gaussianBlock n s).prod ((gaussianBlock n u).prod (gaussianBlock n v)) := by
  let E := Block n
  let G := fun w => gaussianBlock n w
  let F₁ : (E × E) × E ≃ᵐ E × E × E := MeasurableEquiv.prodAssoc
  let F₂ : (E × E) × E → (E × E) × E := Prod.map Prod.swap id
  have h₂ : Measurable F₂ := measurable_swap.prodMap measurable_id
  have h₁ : MeasurePreserving F₁ ((G u).prod (G s) |>.prod (G v))
      ((G u).prod ((G s).prod (G v))) := measurePreserving_prodAssoc _ _ _
  have h₃ : MeasurePreserving F₁ ((G s).prod (G u) |>.prod (G v))
      ((G s).prod ((G u).prod (G v))) := measurePreserving_prodAssoc _ _ _
  have h₂map : (((G u).prod (G s)).prod (G v)).map F₂ =
      ((G s).prod (G u)).prod (G v) := by
    change Measure.map (Prod.map Prod.swap id) _ = _
    rw [← map_prod_map _ _ measurable_swap measurable_id, Measure.map_id, Measure.prod_swap]
  change ((G u).prod ((G s).prod (G v))).map (F₁ ∘ (F₂ ∘ F₁.symm)) = _
  rw [← Measure.map_map F₁.measurable (h₂.comp F₁.symm.measurable),
    ← Measure.map_map h₂ F₁.symm.measurable, h₁.symm.map_eq, h₂map, h₃.map_eq]

set_option maxHeartbeats 1400000 in
/-- The final estimation residual has the correct Gaussian law and is
independent of the side information and auxiliary. The reconstruction
has the stated variance under the original random-input law. -/
theorem cascade_gaussian_witness_marginals (n : ℕ) {v D : ℝ}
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
    let E := fun z => X z-T z
    μ.map E = gaussianBlock n D ∧ μ.map T = gaussianBlock n (1-D) ∧
      IndepFun E (fun z => (U z,Y z)) μ := by
  intro s w a b μ X Y U T E
  let B := Block n
  let S := fun z => U z-a • Y z
  let I := fun z => (Y z,E z,S z)
  let J := fun z => (E z,Y z,S z)
  let M := fun z => (Y z,S z)
  let G := fun x => gaussianBlock n x
  have hs : 0 < s := by dsimp [s]; positivity
  have hw : 0 < w := (cascade_gaussian_witness_update_algebra hv hD₀ hD).1
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := div_pos hs (add_pos hs hw)
  have hY : Measurable Y := by unfold Y; fun_prop
  have hU : Measurable U := by unfold U; fun_prop
  have hE : Measurable E := by unfold E X T; fun_prop
  have hS : Measurable S := by unfold S; fun_prop
  have hI : Measurable I := hY.prodMk (hE.prodMk hS)
  have hJ : Measurable J := hE.prodMk (hY.prodMk hS)
  have hM : Measurable M := hY.prodMk hS
  have hIm : μ.map I = (G (1+v)).prod ((G D).prod (G (s+w))) :=
    cascade_gaussian_witness_triple_law n hv hD₀ hD
  have hJm : μ.map J = (G D).prod ((G (1+v)).prod (G (s+w))) := by
    let F := fun z : B × B × B => (z.2.1, z.1, z.2.2)
    have hF : Measurable F := by unfold F; fun_prop
    change μ.map (F ∘ I) = _
    rw [← Measure.map_map hF hI,hIm]
    exact gaussian_map_separate_observation (1+v) D (s+w)
  have hEm : μ.map E = G D := by
    change μ.map ((Prod.fst : B × B × B → B) ∘ J) = _
    rw [← Measure.map_map measurable_fst hJ,hJm, map_fst_prod, measure_univ, one_smul]
  have hMm : μ.map M = (G (1+v)).prod (G (s+w)) := by
    change μ.map ((Prod.snd : B × B × B → B × B) ∘ J) = _
    rw [← Measure.map_map measurable_snd hJ,hJm, map_snd_prod, measure_univ, one_smul]
  let K : B × B → B × B := fun x => (a • x.1,b • x.2)
  have hKa : Measurable (fun x : B => a • x) := by
    change Measurable (a • (id : B → B))
    exact measurable_id.const_smul _
  have hKb : Measurable (fun x : B => b • x) := by
    change Measurable (b • (id : B → B))
    exact measurable_id.const_smul _
  have hK : Measurable K := hKa.prodMap hKb
  have hA : Measurable (fun x : B × B => x.1+x.2) := measurable_fst.add measurable_snd
  have hTm : μ.map T = G (1-D) := by
    change μ.map ((fun x : B × B => x.1+x.2) ∘ (K ∘ M)) = _
    rw [← Measure.map_map hA (hK.comp hM), ← Measure.map_map hK hM, hMm]
    change (((G (1+v)).prod (G (s+w))).map (Prod.map (fun x => a • x) (fun x => b • x))).map _ = _
    rw [← map_prod_map _ _ hKa hKb, cascade_gaussian_block_scale n a (by positivity),
      cascade_gaussian_block_scale n b (by positivity),
      cascade_gaussian_block_add n (by positivity) (by positivity)]
    exact congrArg G (cascade_gaussian_witness_update_algebra hv hD₀ hD).2.2.2.2
  refine ⟨hEm,hTm,?_⟩
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hInd : IndepFun E M μ := by
    apply (indepFun_iff_map_prod_eq_prod_map_map hE.aemeasurable hM.aemeasurable).2
    change μ.map J = (μ.map E).prod (μ.map M)
    rw [hJm,hEm,hMm]
  let F : B × B → B × B := fun z => (z.2+a • z.1,z.1)
  have hF : Measurable F := by unfold F; fun_prop
  have hComp : F ∘ M = (fun z => (U z,Y z)) := by
    funext z
    dsimp [F,M,S]
    rw [sub_add_cancel]
  rw [← hComp]
  exact hInd.comp measurable_id hF

end InfoTheory.PaperProofs.CascadeRateDistortion
