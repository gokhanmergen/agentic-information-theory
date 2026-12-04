import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianCellInformation
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianAxisEntropy
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Log determinant bound for Gaussian posteriors on Borel cells

The finite moments of the tilt define the posterior covariance. A diagonal
Gaussian reference in its orthonormal eigenbasis bounds its entropy, and
the elementary logarithm inequality bounds its log determinant by its trace.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators RealInnerProductSpace

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Lebesgue density of the actual conditional posterior on the encoder cell. -/
noncomputable def cascadeGaussianCellDensity {n : ℕ} (A : Set (E n)) (v : ℝ)
    (y : E n) : E n → ℝ := A.indicator (cascadeGaussianCellTilt A v y)

private theorem measurable_cellTilt {n : ℕ} (A : Set (E n)) (v : ℝ) (y : E n) :
    Measurable (cascadeGaussianCellTilt A v y) := by
  unfold cascadeGaussianCellTilt gaussianCellWeight
  fun_prop

/-- The actual cell posterior is the volume density obtained by zero
extension of the normalized tilt. -/
theorem gaussianCellPosterior_eq_cellDensity {n : ℕ} {A : Set (E n)} (hAm : MeasurableSet A)
    (v : ℝ) (y : E n) :
    gaussianCellPosterior A v y =
      volume.withDensity (fun x => ENNReal.ofReal (cascadeGaussianCellDensity A v y x)) := by
  unfold gaussianCellPosterior
  rw [← withDensity_indicator hAm]
  congr 1
  funext x
  by_cases hx : x ∈ A <;> simp [cascadeGaussianCellDensity, cascadeGaussianCellTilt, hx]

/-- Polynomial moments on each positive-volume cell are locally finite at
every observation. -/
theorem integrable_gaussianCellPosterior_norm_pow {n : ℕ} (A : Set (E n))
    {v : ℝ} (hv : 0 < v) (hA : volume A ≠ 0) (y : E n) (k : ℕ) :
    Integrable (fun x => ‖x‖ ^ k) (gaussianCellPosterior A v y) := by
  let a := (1+v⁻¹)/2
  let θ := v⁻¹ • y
  let Z := gaussianCellPartition A a θ
  have ha : 0 < a := by dsimp [a]; positivity
  have hZ : 0 < Z := gaussianCellPartition_pos A ha hA θ
  change Integrable (fun x => ‖x‖ ^ k) ((volume.restrict A).withDensity
    (fun x => ENNReal.ofReal (cascadeGaussianCellTilt A v y x)))
  rw [integrable_withDensity_iff_integrable_smul' (measurable_cellTilt _ _ _).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h' := (integrable_gaussianCellWeight_norm_pow A ha θ k).div_const Z
  convert h' using 1
  funext x
  rw [ENNReal.toReal_ofReal (show 0 ≤ cascadeGaussianCellTilt A v y x from
    div_nonneg (Real.exp_pos _).le hZ.le), smul_eq_mul]
  unfold cascadeGaussianCellTilt
  ring

/-- Centering the posterior at any fixed vector preserves finite squared norm. -/
theorem integrable_gaussianCellPosterior_center_sq {n : ℕ} (A : Set (E n))
    {v : ℝ} (hv : 0 < v) (hA : volume A ≠ 0) (y c : E n) :
    Integrable (fun x => ‖x-c‖ ^ 2) (gaussianCellPosterior A v y) := by
  letI := gaussianCellPosterior_isProbabilityMeasure A hv hA y
  have h := ((integrable_gaussianCellPosterior_norm_pow A hv hA y 2).const_mul 2).add
    (integrable_const (2 * ‖c‖^2))
  refine h.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htriangle := norm_sub_le x c
  have hsquare : ‖x-c‖ ^ 2 ≤ (‖x‖+‖c‖)^2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) htriangle 2
  change ‖x-c‖^2 ≤ 2*‖x‖^2 + 2*‖c‖^2
  nlinarith only [hsquare, sq_nonneg (‖x‖-‖c‖)]

/-- The conditional covariance eigenvalues used in the entropy bound are
positive and equal to the actual directional posterior variances. -/
theorem gaussianCellPosterior_direction_variance {n : ℕ} (A : Set (E n))
    {v : ℝ} (hv : 0 < v) (hA : volume A ≠ 0) (y u : E n) :
    (∫ x, ⟪u,x - gaussianObservationMean A v y⟫ ^ 2 ∂(gaussianCellPosterior A v y)) =
      ⟪u, gaussianCellCovariance A ((1+v⁻¹)/2) (v⁻¹ • y) u⟫ := by
  let a := (1+v⁻¹)/2
  let θ := v⁻¹ • y
  let Z := gaussianCellPartition A a θ
  have ha : 0 < a := by dsimp [a]; positivity
  have hZ : 0 < Z := gaussianCellPartition_pos A ha hA θ
  rw [gaussianCellCovariance_inner A ha hA]
  change (∫ x, ⟪u,x - gaussianCellMean A a θ⟫ ^ 2 ∂(volume.restrict A).withDensity
      (fun x => ENNReal.ofReal (cascadeGaussianCellTilt A v y x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_cellTilt _ _ _).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (show 0 ≤ cascadeGaussianCellTilt A v y x from
    div_nonneg (Real.exp_pos _).le hZ.le), smul_eq_mul]
  unfold cascadeGaussianCellTilt
  ring

/-- The unit-mass cell posterior has an integrable log density at every observation. -/
theorem integrable_gaussianCellPosterior_log_density {n : ℕ} (A : Set (E n))
    (hAm : MeasurableSet A) {v : ℝ} (hv : 0 < v) (hA : volume A ≠ 0) (y : E n) :
    Integrable (fun x => Real.log (cascadeGaussianCellDensity A v y x))
      (gaussianCellPosterior A v y) := by
  let u := v/(1+v)
  let c : E n := (1+v)⁻¹ • y
  let P := gaussianCellPosterior A v y
  let w := cascadeGaussianCellProbability A v y
  have hu : 0 < u := by dsimp [u]; positivity
  have hP := gaussianCellPosterior_isProbabilityMeasure A hv hA y
  letI : IsProbabilityMeasure P := hP
  have hMem : ∀ᵐ x ∂P, x ∈ A :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (μ := volume) hAm)
  show Integrable (fun x => Real.log (cascadeGaussianCellDensity A v y x)) P
  refine ((integrable_const (-((n : ℝ)/2 * Real.log (2 * Real.pi * u)) - Real.log w)).sub
    ((integrable_gaussianCellPosterior_center_sq A hv hA y c).div_const (2*u))).congr ?_
  filter_upwards [hMem] with x hx
  simp only [Pi.sub_apply, cascadeGaussianCellDensity, indicator_of_mem hx]
  have h := cascade_gaussian_cell_log_density A hv hA hx y
  change -Real.log (cascadeGaussianCellTilt A v y x) =
    -Real.log (gaussianBlockDensity u (x-c)) + Real.log w at h
  rw [cascade_gaussian_density_log hu] at h
  linarith

private theorem integrable_gaussianCell_direction_sq {n : ℕ} (A : Set (E n))
    {v : ℝ} (hv : 0 < v) (hA : volume A ≠ 0) (y c u : E n) :
    Integrable (fun x => ⟪u,x-c⟫ ^ 2) (gaussianCellPosterior A v y) := by
  refine ((integrable_gaussianCellPosterior_center_sq A hv hA y c).const_mul (‖u‖^2)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  rw [← sq_abs ⟪u,x-c⟫]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

set_option maxHeartbeats 1000000 in
/-- The cell entropy lower-bounds the log determinant, which is in turn
bounded by the actual squared posterior residual. -/
theorem cascade_gaussian_cell_logdet_bounds {n : ℕ} (A : Set (E n))
    (hAm : MeasurableSet A) {v : ℝ} (hv : 0 < v) (hA : volume A ≠ 0) (y : E n) :
    let S := gaussianCellCovariance A ((1+v⁻¹)/2) (v⁻¹ • y)
    let P := gaussianCellPosterior A v y
    let h := -(∫ x, Real.log (cascadeGaussianCellDensity A v y x) ∂P)
    2*h - n * Real.log (2 * Real.pi * Real.exp 1) ≤ Real.log S.det ∧
      Real.log S.det ≤ ∫ x, ‖x-gaussianObservationMean A v y‖ ^ 2 ∂P := by
  intro S P h
  let a := (1+v⁻¹)/2
  let θ := v⁻¹ • y
  let m := gaussianObservationMean A v y
  have ha : 0 < a := by dsimp [a]; positivity
  let hS := gaussianCellCovariance_symmetric A ha hA θ
  have hDimension : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  let b := hS.eigenvectorBasis hDimension
  let eig := hS.eigenvalues hDimension
  have hvS (i : Fin n) : S (b i) = eig i • b i := hS.apply_eigenvectorBasis hDimension i
  have he (i : Fin n) : ⟪b i,S (b i)⟫ = eig i := by
    rw [hvS, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
  have hp (i : Fin n) : 0 < eig i :=
    he i ▸ gaussianCellCovariance_pos A ha hA θ (b i) (b.toBasis.ne_zero i)
  have hBal (i : Fin n) : (∫ x, (b.repr (x-m) i)^2 ∂P) = eig i := by
    simp_rw [b.repr_apply_apply]
    exact (gaussianCellPosterior_direction_variance A hv hA y (b i)).trans (he i)
  have hInt (i : Fin n) : Integrable (fun x => (b.repr (x-m) i)^2) P := by
    simp_rw [b.repr_apply_apply]
    exact integrable_gaussianCell_direction_sq A hv hA y m (b i)
  let p := cascadeGaussianCellDensity A v y
  have hLaw : P = volume.withDensity (fun x => ENNReal.ofReal (p x)) :=
    gaussianCellPosterior_eq_cellDensity hAm v y
  have hpMeas : Measurable p := (measurable_cellTilt A v y).indicator hAm
  have hp₀ (x : E n) : 0 ≤ p x := by
    have hZ := gaussianCellPartition_pos A ha hA θ
    by_cases hx : x ∈ A
    · rw [show p x = cascadeGaussianCellTilt A v y x from indicator_of_mem hx _]
      exact div_nonneg (Real.exp_pos _).le hZ.le
    · exact le_of_eq (indicator_of_notMem hx _).symm
  have hProb : IsProbabilityMeasure P := gaussianCellPosterior_isProbabilityMeasure A hv hA y
  have hLog : Integrable (fun x => Real.log (p x)) P :=
    integrable_gaussianCellPosterior_log_density A hAm hv hA y
  have hent := cascade_axis_entropy_bound eig hp b m p hpMeas hp₀
    (hLaw ▸ hProb) (hLaw ▸ hLog) (fun i => hLaw ▸ hInt i) (fun i => hLaw ▸ (hBal i).le)
  rw [← hLaw] at hent
  have hEig : S.det = ∏ i, eig i := hS.det_eq_prod_eigenvalues hDimension
  have hld : Real.log S.det = ∑ i, Real.log (eig i) := by
    rw [hEig, Real.log_prod fun i _ => (hp i).ne']
  have hconst : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hs : (∑ i, Real.log (2 * Real.pi * Real.exp 1 * eig i)) =
      (n : ℝ) * Real.log (2 * Real.pi * Real.exp 1) + Real.log S.det := by
    simp_rw [Real.log_mul hconst.ne' (hp _).ne']
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hld]
  constructor
  · change 2 * (-(∫ x, Real.log (p x) ∂P)) - _ ≤ _
    rw [hs] at hent
    linarith
  · have hsum : (∫ x, ‖x-m‖^2 ∂P) = ∑ i, eig i := by
      have hnorm (x : E n) : ‖x-m‖^2 = ∑ i, (b.repr (x-m) i)^2 := by
        rw [← b.repr.norm_map (x-m), EuclideanSpace.real_norm_sq_eq]
      simp_rw [hnorm]
      rw [integral_finsetSum _ (fun i _ => hInt i)]
      exact Finset.sum_congr rfl (fun i _ => hBal i)
    rw [hld, hsum]
    exact Finset.sum_le_sum (fun i _ => (Real.log_le_sub_one_of_pos (hp i)).trans (by linarith))

end InfoTheory.PaperProofs.CascadeRateDistortion
