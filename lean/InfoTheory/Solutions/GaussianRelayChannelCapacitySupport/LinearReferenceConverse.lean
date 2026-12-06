import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.GaussianReference
import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.GaussianRotation

open MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

private theorem log_det_add_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    Real.log (1 + A).det = ∑ i, Real.log (1 + hA.isHermitian.eigenvalues i) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hdiag : star U * A * U = diagonal hA.isHermitian.eigenvalues := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq, U]
      using hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hdiag' : star U * (1 + A) * U =
      diagonal (fun i => 1 + hA.isHermitian.eigenvalues i) := by
    rw [Matrix.mul_add, Matrix.add_mul, mul_one, hU, hdiag]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.add_apply, hij]
  have hdetU : (star U).det * U.det = 1 := by
    rw [← det_mul,hU,det_one]
  have he : (1 + A).det = ∏ i, (1 + hA.isHermitian.eigenvalues i) := by
    calc
      _ = (star U * (1 + A) * U).det := by
        rw [det_mul, det_mul, mul_right_comm, hdetU, one_mul]
      _ = _ := by rw [hdiag', det_diagonal]
  rw [he, Real.log_prod]
  exact fun i _ => (add_pos_of_pos_of_nonneg zero_lt_one (hA.eigenvalues_nonneg i)).ne'

private theorem empirical_ref_sum {n M : ℕ} (hM : 0 < M) (x : Fin M → Fin n → ℝ)
    (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (hm : ∀ i, empiricalMoment x i i = s i) :
    (1 / (M : ℝ)) * (∑ m, ∫ y, vectorReferenceLLR (x m) (fun i => 1 + s i) y
      ∂(vectorGaussian (x m) (fun _ => 1))) = (1 / 2) * ∑ i, Real.log (1 + s i) := by
  have hv (i) : 0 < 1 + s i := by linarith [hs i]
  simp_rw [(vectorReference_integral _ _ hv).2]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum (Finset.univ : Finset (Fin n)) _ (1 / (M : ℝ))]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmean : (M : ℝ)⁻¹ * ∑ m, (x m i)^2 = s i := by
    rw [← hm i, empiricalMoment_apply]
    simp only [pow_two]
  have hMr : 0 < (M : ℝ) := Nat.cast_pos.2 hM
  have hsm : (∑ m, (x m i)^2) = (M : ℝ) * s i := by
    field_simp [hMr.ne'] at hmean
    linarith only [hmean]
  calc
    _ = (1 / 2) * Real.log (1 + s i) - 1 / 2 + (1 + s i) / (2 * (1 + s i)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, one_div, hsm]
      field_simp [hMr.ne', (hv i).ne'] <;> ring
    _ = _ := by
      rw [show (1 + s i) / (2 * (1 + s i)) = 1 / 2 by field_simp [(hv i).ne']]
      ring

/-- The Gaussian meta-converse after rotating the code's empirical second
moment matrix. Means may be arbitrary and the average error is preserved. -/
theorem gaussian_linear_reference_converse {n M : ℕ} (hM : 0 < M)
    (x : Fin M → Fin n → ℝ) (dec : (Fin n → ℝ) → Fin M) (hdec : Measurable dec) :
    let err : ℝ≥0∞ :=
      (M : ℝ≥0∞)⁻¹ * ∑ m, (awgnNoise n 1) {z | dec (x m + z) ≠ m}
    (1 - err.toReal) * Real.log (M : ℝ) ≤
      (1 / 2) * Real.log (1 + empiricalMoment x).det + 1 := by
  dsimp only
  let A := empiricalMoment x
  have hA : A.PosSemidef := empiricalMoment_posSemidef x
  let b := hA.isHermitian.eigenvectorBasis
  let e := rotateGaussian b
  let s := hA.isHermitian.eigenvalues
  let v : Fin n → ℝ := fun i => 1 + s i
  have hv (i : Fin n) : 0 < v i := add_pos_of_pos_of_nonneg zero_lt_one (hA.eigenvalues_nonneg i)
  let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  let m := fun j => e (x j)
  have hdiag : star U * A * U = diagonal s := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq, U, s]
      using hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hsecond : empiricalMoment m = diagonal s := by
    have hrot (j : Fin M) : m j = star U *ᵥ x j := rotateGaussian_eigenvector hA.isHermitian (x j)
    have heq : m = fun j => star U *ᵥ x j := funext hrot
    have hUt : (star U).transpose = U := by
      ext i j
      simp
    rw [heq, ← mulVec_empiricalMoment, hUt]
    exact hdiag
  have hmeans (i : Fin n) : empiricalMoment m i i = s i := by rw [hsecond, diagonal_apply_eq]
  let Q := vectorGaussian 0 v
  let P := fun j => vectorGaussian (m j) (fun _ => 1)
  let dec' := dec ∘ e.symm
  have hdec' : Measurable dec' := hdec.comp e.symm.measurable
  have h := Bridge.meta_converse_avg_error
    (ι := Fin M) (by simpa using Nat.succ_le_of_lt hM) P Q dec' hdec'
    (fun j => vectorReferenceLLR (m j) v) (fun j => measurable_vectorReferenceLLR _ _)
    (fun j => (vectorReference_integral _ _ hv).1) (fun j => vectorReference_withDensity _ _ hv)
  simp only [Fintype.card_fin] at h
  have hp (j : Fin M) : P j {y | dec' y ≠ j} = (awgnNoise n 1) {z | dec (x j + z) ≠ j} := by
    have hmeas : MeasurableSet {y | dec' y ≠ j} :=
      (hdec' (measurableSet_singleton j)).compl
    change vectorGaussian (m j) (fun _ => 1) {y | dec' y ≠ j} = _
    rw [← vectorGaussian_unit_shift]
    conv_lhs => rw [← rotateGaussian_map b]
    rw [Measure.map_map (by fun_prop) e.measurable, Measure.map_apply (by fun_prop) hmeas]
    apply congrArg (awgnNoise n 1)
    ext z
    change dec (e.symm (m j + e z)) ≠ j ↔ dec (x j + z) ≠ j
    rw [show m j + e z = e (x j + z) from (rotateGaussian_add b _ _).symm,
      MeasurableEquiv.symm_apply_apply]
  simp_rw [hp] at h
  change _ ≤ (1 / (M : ℝ)) * (∑ j, ∫ y, vectorReferenceLLR (m j) v y ∂(P j)) + 1 at h
  rw [empirical_ref_sum hM m s hA.eigenvalues_nonneg hmeans, ← log_det_add_one hA] at h
  exact h

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
