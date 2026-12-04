import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianDeterminantIntegrability
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianEncoderPartition

/-!
# First-hop rate, posterior residual and logarithmic determinant

Comparing each posterior cell to a Gaussian at a common reference variance
gives the Pythagorean residual floor after averaging. The corresponding
average log determinant follows from the pointwise spectral entropy bound.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The conditional Gaussian cross-entropy inequality retains the actual
conditional squared residual and accepts any fixed positive reference variance. -/
theorem cascade_gaussian_cell_entropy_tangent {n : ℕ} (A : Set (Block n))
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) {v s : ℝ} (hv : 0 < v) (hs : 0 < s)
    (y : Block n) :
    let P := gaussianCellPosterior A v y
    let T := gaussianObservationMean A v y
    let p := cascadeGaussianCellDensity A v y;
    -(∫ x, Real.log (p x) ∂P) ≤
      (n : ℝ)/2 * Real.log (2 * Real.pi * s) + (∫ x, ‖x-T‖^2 ∂P) / (2*s) := by
  intro P T p
  let q := fun x => gaussianBlockDensity s (x-T)
  have hd := measurable_gaussian_cell_density_joint hA hAv hv
  have hsec : Measurable (fun x : Block n => (x,y)) := measurable_prodMk_right
  have hp : Measurable p := by
    simpa only [Function.comp_def, Prod.fst, Prod.snd] using
      (hd.comp (g := fun z : Block n × Block n => cascadeGaussianCellDensity A v z.2 z.1)
        (f := fun x : Block n => (x,y)) hsec)
  have hp₀ (x : Block n) : 0 ≤ p x := by
    by_cases hx : x ∈ A
    · rw [show p x = cascadeGaussianCellTilt A v y x from indicator_of_mem hx _]
      have hZ := gaussianCellPartition_pos A (by positivity : 0 < (1+v⁻¹)/2) hAv (v⁻¹ • y)
      exact div_nonneg (Real.exp_pos _).le hZ.le
    · simp [p, cascadeGaussianCellDensity, hx]
  have hq : Measurable q := (continuous_gaussianBlockDensity s).measurable.comp (measurable_id.sub_const T)
  have hq₀ (x : Block n) : 0 < q x := by unfold q gaussianBlockDensity; positivity
  letI : IsProbabilityMeasure P := gaussianCellPosterior_isProbabilityMeasure A hv hAv y
  have hP : P = volume.withDensity (fun x => ENNReal.ofReal (p x)) :=
    gaussianCellPosterior_eq_cellDensity hA v y
  have hProb : IsProbabilityMeasure
      (volume.withDensity (fun x => ENNReal.ofReal (p x))) := hP ▸ inferInstanceAs (IsProbabilityMeasure P)
  have hLogP : Integrable (fun x => Real.log (p x)) P :=
    integrable_gaussianCellPosterior_log_density A hA hv hAv y
  have hMom : Integrable (fun x => ‖x-T‖^2) P :=
    integrable_gaussianCellPosterior_center_sq A hv hAv y T
  have hQ (x : Block n) : Real.log (q x) =
      -((n : ℝ)/2 * Real.log (2 * Real.pi * s)) - ‖x-T‖^2 / (2*s) :=
    cascade_gaussian_density_log hs _
  have hLogQ : Integrable (fun x => Real.log (q x)) P := by
    simp_rw [hQ]
    exact (integrable_const _).sub (hMom.div_const _)
  have ht := cascade_entropy_le_cross_entropy volume p q hp hq hp₀ hq₀ hProb
    (cascade_isotropic_reference_prob hs T) (hP ▸ hLogP) (hP ▸ hLogQ)
  rw [← hP] at ht
  refine ht.trans ?_
  simp_rw [hQ]
  rw [integral_sub (integrable_const _) (hMom.div_const _), integral_const, probReal_univ,
    one_smul, integral_div]
  ring_nf <;> linarith

set_option maxHeartbeats 1000000 in
/-- The first-hop size bound forces the stated squared residual floor and
the averaged logarithmic determinant lower bound, both for the actual
finite cell law. -/
theorem cascade_gaussian_encoder_residual_floor {n : ℕ} {M : Type*} [Fintype M] [Nonempty M]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    (f : Block n → M) (hf : Measurable f) {R v : ℝ} (hv : 0 < v)
    (hR : (Fintype.card M : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R)) :
    let A := fun m => f ⁻¹' {m}
    let v₀ := cascadeVarianceFloor v R
    let μ := fun m => (gaussianCellJointLaw n (A m) v).snd
    let t := fun m y => ∫ x, ‖x-gaussianObservationMean (A m) v y‖^2
      ∂(gaussianCellPosterior (A m) v y)
    let d := fun m y => Real.log (gaussianCellCovariance (A m) ((1+v⁻¹)/2) (v⁻¹ • y)).det
    (n : ℝ)*v₀ ≤ (∑ m, ∫ y, t m y ∂(μ m)) ∧
      (n : ℝ)*Real.log v₀ ≤ (∑ m, ∫ y, d m y ∂(μ m)) := by
  intro A v₀ μ t d
  let u := v/(1+v)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv₀ : 0 < v₀ := mul_pos hu (Real.exp_pos _)
  let K := Real.log (2 * Real.pi * Real.exp 1)
  let L := (n : ℝ)/2 * Real.log (2 * Real.pi * v₀)
  let h := fun m y => -(∫ x, Real.log (cascadeGaussianCellDensity (A m) v y x)
    ∂(gaussianCellPosterior (A m) v y))
  let w := fun m => (gaussianBlock n 1 (A m)).toReal
  have hA (m : M) : MeasurableSet (A m) := hf (measurableSet_singleton m)
  have hw : (∑ m, w m) = 1 := cascade_gaussian_encoder_mass_sum f hf
  have hHop := cascade_gaussian_first_hop_entropy f hf hv
  obtain ⟨⟨_,hH⟩,hHi,hEq⟩ := hHop
  have hCharge := cascade_gaussian_message_charge hR
  have hLogV : Real.log v₀ = Real.log u - 2*R*Real.log 2 := by
    change Real.log (u * Real.exp (-(2*R*Real.log 2))) = _
    rw [Real.log_mul hu.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hLogC : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hLogFloor : Real.log (2 * Real.pi * Real.exp 1 * u) - 2*R*Real.log 2 = K + Real.log v₀ := by
    rw [Real.log_mul hLogC.ne' hu.ne', hLogV]
    dsimp only [K]
    ring
  have hFloor : (n : ℝ)/2 * (K + Real.log v₀) ≤ (∑ m, ∫ y, h m y ∂(μ m)) := by
    change (∑ m, ∫ y, h m y ∂(μ m)) = (n : ℝ)/2 *
      Real.log (2 * Real.pi * Real.exp 1 * u) - _ at hEq
    rw [hEq, ← hLogFloor]
    linarith only [hH,hCharge]
  have hwμ (m : M) : (μ m).real univ = w m := by
    by_cases hMa : volume (A m) = 0
    · have hNull := cascade_gaussian_null_cell (hA m) hMa hv
      have hAC : gaussianBlock n 1 ≪ (volume : Measure (Block n)) := by
        rw [gaussianBlock_eq_density n (by norm_num : (0 : ℝ) < 1)]
        exact withDensity_absolutelyContinuous _ _
      simp [μ,w,hNull,Measure.snd,hAC hMa]
    · have hm := cascade_gaussian_observation_mass (hA m) hMa v
      haveI := gaussianCellObservationLaw_isProbabilityMeasure n (hA m) hMa v
      change ((gaussianCellJointLaw n (A m) v).snd).real univ = _
      rw [hm, measureReal_def, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hCell (m : M) :
      (∫ y, h m y ∂(μ m)) ≤ w m * L + (∫ y, t m y ∂(μ m))/(2*v₀) ∧
      2 * (∫ y, h m y ∂(μ m)) - w m * ((n : ℝ)*K) ≤ (∫ y, d m y ∂(μ m)) := by
    by_cases hMa : volume (A m) = 0
    · have hNull := cascade_gaussian_null_cell (hA m) hMa hv
      have hμ : μ m = 0 := by simp [μ,hNull,Measure.snd]
      have hw₀ : w m = 0 := by rw [← hwμ m,hμ]; rfl
      simp [hμ,hw₀]
    have hMass := cascade_gaussian_observation_mass (hA m) hMa v
    letI := gaussianCellObservationLaw_isProbabilityMeasure n (hA m) hMa v
    letI : IsFiniteMeasure (μ m) := ⟨by
      change ((gaussianCellJointLaw n (A m) v).snd) univ < _
      rw [hMass, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact measure_lt_top _ _⟩
    have ht : Integrable (t m) (μ m) :=
      cascade_gaussian_cell_conditional_residual_integrable (A m) (hA m) hMa hv
    have hd' := cascade_gaussian_cell_logdet_integrable (A m) (hA m) hMa hv
    have hd : Integrable (d m) (μ m) := by
      change Integrable (d m) ((gaussianCellJointLaw n (A m) v).snd)
      rw [hMass]
      exact hd'.smul_measure (measure_ne_top _ _)
    have hh : Integrable (h m) (μ m) := hHi m
    have hb (y : Block n) : h m y ≤ L + t m y / (2*v₀) :=
      cascade_gaussian_cell_entropy_tangent (A m) (hA m) hMa hv hv₀ y
    have hld (y : Block n) : 2*h m y - (n : ℝ)*K ≤ d m y :=
      (cascade_gaussian_cell_logdet_bounds (A m) (hA m) hv hMa y).1
    have hi := integral_mono hh ((integrable_const L).add (ht.div_const _)) hb
    have hj := integral_mono ((hh.const_mul 2).sub (integrable_const ((n : ℝ)*K))) hd hld
    simp only [Pi.add_apply, Pi.sub_apply] at hi hj
    rw [integral_add (integrable_const L) (ht.div_const _), integral_const, smul_eq_mul, hwμ,
      integral_div] at hi
    rw [integral_sub (hh.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul, hwμ] at hj
    exact ⟨hi,hj⟩
  have hTrace := Finset.sum_le_sum (fun m (_ : m ∈ Finset.univ) => (hCell m).1)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, ← Finset.sum_div] at hTrace
  have hKlog : K = Real.log (2 * Real.pi) + 1 := by
    dsimp [K]
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  have hLlog : Real.log (2 * Real.pi * v₀) = Real.log (2 * Real.pi) + Real.log v₀ :=
    Real.log_mul (by positivity) hv₀.ne'
  have hRay : (n : ℝ)/2 ≤ (∑ m, ∫ y, t m y ∂(μ m))/(2*v₀) := by
    have hBase := hFloor.trans hTrace
    dsimp only [L] at hBase
    rw [hKlog,hLlog] at hBase
    linarith only [hBase]
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < 2*v₀)] at hRay
    convert hRay using 1 <;> ring
  · have hDet := Finset.sum_le_sum (fun m (_ : m ∈ Finset.univ) => (hCell m).2)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul] at hDet
    linarith only [hFloor,hDet]

end InfoTheory.PaperProofs.CascadeRateDistortion
