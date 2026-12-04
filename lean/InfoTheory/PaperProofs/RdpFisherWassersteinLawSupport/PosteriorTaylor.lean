import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.WeakScore
import Mathlib.Analysis.Calculus.TaylorIntegral
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ConditionalDistortion

/-!
# Taylor estimates for compact smooth test functions

The two remainder bounds allow a quadratic Gaussian-weighted majorant
and a cubic local estimate for posterior increments. The coordinate
formulas make the conditional linear term and the Gaussian trace explicit.
-/

open MeasureTheory Filter Set
open scoped BigOperators ContDiff Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

/-- The Hessian evaluated twice on one direction. -/
def directionalHessian (φ : (Fin d → ℝ) → ℝ) (x v : Fin d → ℝ) : ℝ :=
  iteratedFDeriv ℝ 2 φ x (fun _ => v)

/-- The second-order Taylor remainder in the posterior-drift proof. -/
def posteriorTaylorRemainder (φ : (Fin d → ℝ) → ℝ) (x v : Fin d → ℝ) : ℝ :=
  φ (x + v) - φ x - fderiv ℝ φ x v - directionalHessian φ x v / 2

private theorem compactDerivativeBound (φ : (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hcompact.iteratedFDeriv n).exists_bound_of_continuous
    (hφ.continuous_iteratedFDeriv (by simp))
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

private theorem integral_directionalDerivative_bound
    (φ : (Fin d → ℝ) → ℝ) (k n : ℕ) {C : ℝ}
    (h : ∀ x, ‖iteratedFDeriv ℝ n φ x‖ ≤ C) (x v : Fin d → ℝ) :
    |∫ t : ℝ in 0..1, (1 - t) ^ k * iteratedFDeriv ℝ n φ (x + t • v) (fun _ => v)| ≤ C * ‖v‖ ^ n := by
  have hs := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := C * ‖v‖ ^ n)
    (f := fun t => (1 - t) ^ k * iteratedFDeriv ℝ n φ (x + t • v) (fun _ => v))
  simp only [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hs
  apply hs
  intro t ht
  have ht' := Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht
  have ha : |(1 - t) ^ k| ≤ 1 := by
    rw [abs_pow, abs_of_nonneg (sub_nonneg.mpr ht'.2)]
    exact pow_le_one₀ (sub_nonneg.mpr ht'.2) (sub_le_self _ ht'.1.le)
  have hB : ‖iteratedFDeriv ℝ n φ (x + t • v) (fun _ => v)‖ ≤ C * ‖v‖ ^ n := by
    have hle := (iteratedFDeriv ℝ n φ (x + t • v)).le_opNorm (fun _ => v)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (h _) (by positivity))
  rw [abs_mul]
  exact (mul_le_mul ha hB (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- A compact smooth test has both a global quadratic Taylor remainder bound
and a cubic Taylor remainder bound. -/
theorem posteriorTaylorRemainder_bounds (φ : (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ) :
    ∃ C2 C3 : ℝ, 0 ≤ C2 ∧ 0 ≤ C3 ∧
      ∀ x v, |posteriorTaylorRemainder φ x v| ≤ C2 * ‖v‖ ^ 2 ∧
        |posteriorTaylorRemainder φ x v| ≤ C3 * ‖v‖ ^ 3 := by
  obtain ⟨C2,hC2,h₂⟩ := compactDerivativeBound φ hφ hcompact 2
  obtain ⟨C3,hC3,h₃⟩ := compactDerivativeBound φ hφ hcompact 3
  refine ⟨C2 + C2 / 2, C3 / 2, by positivity, by positivity, fun x v => ⟨?_, ?_⟩⟩
  · have hx := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (f := φ) (x := x) (y := v)
      (fun t _ => (hφ.of_le (by simp)).contDiffAt)
    norm_num [Finset.sum_range_succ, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply,
      smul_eq_mul] at hx
    have hh : |directionalHessian φ x v| ≤ C2 * ‖v‖ ^ 2 := by
      have hle := (iteratedFDeriv ℝ 2 φ x).le_opNorm (fun _ => v)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (h₂ _) (by positivity))
    have he : posteriorTaylorRemainder φ x v =
        (∫ t : ℝ in 0..1, (1 - t) ^ 1 * iteratedFDeriv ℝ 2 φ (x + t • v) (fun _ => v)) -
          directionalHessian φ x v / 2 := by
      unfold posteriorTaylorRemainder
      rw [hx]
      simp only [pow_one]
      ring
    rw [he]
    have hi := integral_directionalDerivative_bound φ 1 2 h₂ x v
    calc
      _ ≤ |∫ t : ℝ in 0..1, (1 - t)^1 * iteratedFDeriv ℝ 2 φ (x + t • v) (fun _ => v)| +
          |directionalHessian φ x v / 2| := abs_sub _ _
      _ ≤ C2 * ‖v‖ ^ 2 + (C2 * ‖v‖ ^ 2) / 2 := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact add_le_add hi (div_le_div_of_nonneg_right hh (by norm_num))
      _ = _ := by ring
  · have hx := map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (f := φ) (x := x) (y := v)
      (fun t _ => (hφ.of_le (by simp)).contDiffAt)
    norm_num [Finset.sum_range_succ, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply,
      smul_eq_mul] at hx
    have he : posteriorTaylorRemainder φ x v =
        (∫ t : ℝ in 0..1, (1 - t) ^ 2 * iteratedFDeriv ℝ 3 φ (x + t • v) (fun _ => v)) / 2 := by
      unfold posteriorTaylorRemainder directionalHessian
      rw [hx]
      ring
    rw [he, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_div_of_nonneg_right
      (integral_directionalDerivative_bound φ 2 3 h₃ x v) (by norm_num)).trans_eq (by ring)

/-- The supremum norm of the coordinate representation is bounded by the
Euclidean length used in the distortion. -/
theorem coordinate_norm_le_sqrt_squaredError (v : Fin d → ℝ) :
    ‖v‖ ≤ Real.sqrt (∑ i, v i ^ 2) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  have hi : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hi

private theorem coordinate_basis_sum (x : Fin d → ℝ) :
    (∑ i : Fin d, x i • Pi.single i (1 : ℝ)) = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · simp

/-- The ordinary coordinate Laplacian of the compact test. -/
def posteriorTestLaplacian (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ (fderiv ℝ φ) x) (Pi.single i 1) (Pi.single i 1)

/-- The directional Hessian expanded in Euclidean coordinates. -/
theorem directionalHessian_eq_sum (φ : (Fin d → ℝ) → ℝ) (x v : Fin d → ℝ) :
    directionalHessian φ x v = ∑ i : Fin d, ∑ j : Fin d,
      (fderiv ℝ (fderiv ℝ φ) x) (Pi.single i 1) (Pi.single j 1) * (v i * v j) := by
  let B := fderiv ℝ (fderiv ℝ φ) x
  let e (i : Fin d) : Fin d → ℝ := Pi.single i 1
  change iteratedFDeriv ℝ 2 φ x (fun _ => v) = _
  rw [iteratedFDeriv_two_apply]
  change B v v = ∑ i : Fin d, ∑ j : Fin d, B (e i) (e j) * (v i * v j)
  have hleft (u : Fin d → ℝ) : B v u = ∑ i : Fin d, v i * B (e i) u := by
    conv_lhs => rw [← coordinate_basis_sum v, map_sum]
    simp [e, smul_eq_mul]
  have hright (i : Fin d) : B (e i) v = ∑ j : Fin d, v j * B (e i) (e j) := by
    conv_lhs => rw [← coordinate_basis_sum v, map_sum]
    simp [e, smul_eq_mul]
  simp_rw [hleft, hright, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Posterior orthogonality kills the linear Taylor term with bounded
coordinate coefficients measurable in the reconstruction. -/
theorem posterior_linear_taylor_integral_zero {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : @Measure Ω m₀) [IsProbabilityMeasure μ] (X Y : Ω → Fin d → ℝ)
    (hY : Measurable Y) (hx : ∀ i, MemLp (fun z => X z i) 2 μ)
    (φ : (Fin d → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    let M := reconstructionPosteriorMean μ X Y
    (∫ z, fderiv ℝ φ (M z) (X z - M z) ∂μ) = 0 := by
  let M := reconstructionPosteriorMean μ X Y
  let e (i : Fin d) : Fin d → ℝ := Pi.single i 1
  let m := MeasurableSpace.comap Y inferInstance
  have hm : m ≤ m₀ := hY.comap_le
  let F (i : Fin d) (z : Ω) := fderiv ℝ φ (M z) (e i)
  let R (i : Fin d) (z : Ω) := X z i - M z i
  have hf (i : Fin d) : StronglyMeasurable[m] (F i) := by
    have hM (j : Fin d) : StronglyMeasurable[m] (fun z => M z j) := stronglyMeasurable_condExp
    have hM' : Measurable[m] M := by
      let : MeasurableSpace Ω := m
      exact measurable_pi_iff.mpr (fun j => (hM j).measurable)
    exact (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp hM').stronglyMeasurable
  have hMmem (i : Fin d) : MemLp (fun z => M z i) 2 μ :=
    (hx i).condExp (by norm_num)
  have hR (i : Fin d) : Integrable (R i) μ :=
    memLp_one_iff_integrable.mp (((hx i).sub (hMmem i)).mono_exponent (by norm_num))
  have hi (i : Fin d) : Integrable (fun z => F i z * R i z) μ := by
    obtain ⟨C, hC⟩ := (hc.fderiv_apply ℝ (e i)).exists_bound_of_continuous
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    refine ((hR i).norm.const_mul (max C 0)).mono'
      ((((hf i).mono hm).aestronglyMeasurable).mul (hR i).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC (M z)).trans (le_max_left _ _)) (norm_nonneg _)
  have hz (i : Fin d) : μ[R i | m] =ᵐ[μ] (0 : Ω → ℝ) := by
    have hiX := memLp_one_iff_integrable.mp ((hx i).mono_exponent (by norm_num))
    have hiM := memLp_one_iff_integrable.mp ((hMmem i).mono_exponent (by norm_num))
    have h := condExp_sub hiX hiM m
    change μ[R i | m] =ᵐ[μ] (fun z => M z i) - μ[(fun z => M z i) | m] at h
    have hMm : StronglyMeasurable[m] (fun z => M z i) := stronglyMeasurable_condExp
    rw [condExp_of_stronglyMeasurable (μ := μ) hm hMm hiM] at h
    simpa only [sub_self] using h
  have hzero (i : Fin d) : (∫ z, F i z * R i z ∂μ) = 0 := by
    have hpull := condExp_mul_of_aestronglyMeasurable_left ((hf i).aestronglyMeasurable)
      (show Integrable (F i * R i) μ from hi i) (hR i)
    calc
      _ = ∫ z, μ[F i * R i | m] z ∂μ := (integral_condExp hm).symm
      _ = ∫ z, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hpull, hz i] with z hz hzero
        rw [hz]
        simp [hzero]
      _ = _ := by simp
  have he (z : Ω) : fderiv ℝ φ (M z) (X z - M z) = ∑ i : Fin d, F i z * R i z := by
    conv_lhs => rw [← coordinate_basis_sum (X z - M z), map_sum]
    simp [F, R, e, smul_eq_mul, Pi.sub_apply, mul_comm]
  change (∫ z, fderiv ℝ φ (M z) (X z - M z) ∂μ) = 0
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [hzero]

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
