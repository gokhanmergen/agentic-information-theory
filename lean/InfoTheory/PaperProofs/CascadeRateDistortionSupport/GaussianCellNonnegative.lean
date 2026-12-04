import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianCellIntegration

/-!
# Nonnegative expectations on Gaussian encoder cells

The Lebesgue integral version of posterior disintegration also applies to
unbounded squared errors, and establishes their finiteness from conditional
moments.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The normalized tilt is jointly measurable in the source and the observation. -/
theorem measurable_gaussian_cell_density_joint {n : ℕ} {A : Set (Block n)}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) {v : ℝ} (hv : 0 < v) :
    Measurable (fun z : Block n × Block n => cascadeGaussianCellDensity A v z.2 z.1) := by
  have hZ : Continuous (gaussianCellPartition A ((1+v⁻¹)/2)) :=
    continuous_iff_continuousAt.2 fun θ =>
      (hasFDerivAt_gaussianCellPartition A (by positivity : 0 < (1+v⁻¹)/2) θ).continuousAt
  have hObs : Continuous (fun z : Block n × Block n => v⁻¹ • z.2) := by
    change Continuous (v⁻¹ • (Prod.snd : Block n × Block n → Block n))
    exact continuous_snd.const_smul _
  have hW : Continuous (fun z : Block n × Block n =>
      gaussianCellWeight ((1+v⁻¹)/2) (v⁻¹ • z.2) z.1) := by
    unfold gaussianCellWeight
    fun_prop
  have hTilt : Measurable (fun z : Block n × Block n => cascadeGaussianCellTilt A v z.2 z.1) :=
    (hW.div₀ (hZ.comp hObs) (fun _ => by
      exact (gaussianCellPartition_pos A (by positivity : 0 < (1+v⁻¹)/2) hAv _).ne')).measurable
  exact hTilt.indicator (measurable_fst hA)

set_option maxHeartbeats 1000000 in
/-- Disintegration of a nonnegative integral through the posterior. -/
theorem cascade_gaussian_cell_lintegral {n : ℕ} {A : Set (Block n)}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) {v : ℝ} (hv : 0 < v)
    (f : Block n × Block n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂(gaussianCellJointLaw n A v)) =
      ∫⁻ y, (∫⁻ x, f (x,y) ∂(gaussianCellPosterior A v y)) ∂(gaussianCellJointLaw n A v).snd := by
  let d := gaussianCellObservationDensity A v
  let p := cascadeGaussianCellDensity A v
  let q := gaussianCellJointDensity A v
  have hpos : 0 < (1+v⁻¹)/2 := by positivity
  have hZ : Continuous (gaussianCellPartition A ((1+v⁻¹)/2)) :=
    continuous_iff_continuousAt.2 fun θ => (hasFDerivAt_gaussianCellPartition A hpos θ).continuousAt
  have hd : Measurable d := by
    unfold d gaussianCellObservationDensity
    exact (((continuous_gaussianBlockDensity v).const_mul _).mul
      (hZ.comp (continuous_const_smul _))).measurable
  have hd₀ (y : Block n) : 0 ≤ d y := by
    have hZ' := gaussianCellPartition_pos A hpos hAv (v⁻¹ • y)
    unfold d gaussianCellObservationDensity gaussianBlockDensity
    positivity
  have hp : Measurable (fun z : Block n × Block n => ENNReal.ofReal (p z.2 z.1)) :=
    (measurable_gaussian_cell_density_joint hA hAv hv).ennreal_ofReal
  have hq : Measurable (fun z => ENNReal.ofReal (q z)) := by
    unfold q gaussianCellJointDensity
    exact (((continuous_gaussianBlockDensity 1).measurable.indicator hA |>.comp measurable_fst).mul
      ((continuous_gaussianBlockDensity v).measurable.comp (measurable_snd.sub measurable_fst))).ennreal_ofReal
  let g : Block n × Block n → ℝ≥0∞ := fun z => ENNReal.ofReal (p z.2 z.1) * f z
  have hg : Measurable g := hp.mul hf
  have hPost (y : Block n) := gaussianCellPosterior_eq_cellDensity hA v y
  have hInt (y : Block n) : (∫⁻ x, f (x,y) ∂(gaussianCellPosterior A v y)) =
      ∫⁻ x, g (x,y) := by
    have hSec : Measurable (fun x : Block n => (x,y)) := measurable_prodMk_right
    have hP : Measurable (fun x : Block n => ENNReal.ofReal (p y x)) := by
      simpa only [Function.comp_def, Prod.fst, Prod.snd] using
        (hp.comp (g := fun z : Block n × Block n => ENNReal.ofReal (p z.2 z.1))
          (f := fun x : Block n => (x,y)) hSec)
    have hF : Measurable (fun x : Block n => f (x,y)) := by
      simpa only [Function.comp_def, Prod.fst, Prod.snd] using
        (hf.comp (g := f) (f := fun x : Block n => (x,y)) hSec)
    rw [hPost y, lintegral_withDensity_eq_lintegral_mul volume hP hF]
    rfl
  have hI : Measurable (fun y => ∫⁻ x, g (x,y)) := hg.lintegral_prod_left'
  rw [gaussianCellJointLaw_snd n hA hAv hv]
  simp_rw [hInt]
  rw [lintegral_withDensity_eq_lintegral_mul volume hd.ennreal_ofReal hI,
    gaussianCellJointLaw_eq_density n hA hv,
    lintegral_withDensity_eq_lintegral_mul (volume.prod volume) hq hf,
    lintegral_prod_symm' _ (hq.mul hf)]
  apply lintegral_congr
  intro y
  have hSec : Measurable (fun x : Block n => (x,y)) := measurable_prodMk_right
  have hGy : Measurable (fun x : Block n => g (x,y)) := by
    simpa only [Function.comp_def, Prod.fst, Prod.snd] using
      (hg.comp (g := g) (f := fun x : Block n => (x,y)) hSec)
  rw [Pi.mul_apply, ← lintegral_const_mul _ hGy]
  apply lintegral_congr
  intro x
  have hFac : q (x,y) = d y * p y x := gaussianCellJointDensity_factor A hv hAv x y
  simp only [Pi.mul_apply, hFac, ENNReal.ofReal_mul (hd₀ y), mul_assoc, g]

end InfoTheory.PaperProofs.CascadeRateDistortion
