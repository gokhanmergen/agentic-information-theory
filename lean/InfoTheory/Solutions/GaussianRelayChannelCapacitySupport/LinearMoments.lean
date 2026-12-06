import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.LinearBridge
import InfoTheory.Bridge.GaussianConverse

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Matrix

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

open Bridge (integral_sq_coord_awgnNoise integrable_sq_coord_awgnNoise
  integral_mul_coord_eq_zero_of_indep_coord)

noncomputable def empiricalMoment {n M : ℕ} (enc : Fin M → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (M : ℝ)⁻¹ • ∑ m, vecMulVec (enc m) (enc m)

theorem empiricalMoment_posSemidef {n M : ℕ} (enc : Fin M → Fin n → ℝ) :
    (empiricalMoment enc).PosSemidef := by
  unfold empiricalMoment
  refine (posSemidef_sum _ fun m _ => ?_).smul (by positivity)
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (enc m)

theorem empiricalMoment_apply {n M : ℕ} (enc : Fin M → Fin n → ℝ) (i j : Fin n) :
    empiricalMoment enc i j = (M : ℝ)⁻¹ * ∑ m, enc m i * enc m j := by
  simp [empiricalMoment, vecMulVec, smul_eq_mul]

theorem empiricalMoment_trace_le {n M : ℕ} (enc : Fin M → Fin n → ℝ) {P : ℝ}
    (hM : 0 < M) (hpow : ∀ m, ∑ i, enc m i ^ 2 ≤ (n : ℝ) * P) :
    (empiricalMoment enc).trace ≤ (n : ℝ) * P := by
  simp only [trace, diag, empiricalMoment_apply, ← Finset.mul_sum, ← pow_two]
  rw [Finset.sum_comm]
  calc
    _ ≤ (M : ℝ)⁻¹ * ∑ _ : Fin M, (n : ℝ) * P :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hpow m) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_mul]

theorem mulVec_empiricalMoment {n M : ℕ} (enc : Fin M → Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    T * empiricalMoment enc * T.transpose = empiricalMoment (fun m => T *ᵥ enc m) := by
  unfold empiricalMoment
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

private theorem gaussian_coords {n : ℕ} (i j : Fin n) :
    Integrable (fun z : Fin n → ℝ => z i * z j) (awgnNoise n 1) ∧
      (∫ z : Fin n → ℝ, z i * z j ∂(awgnNoise n 1)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simpa only [← pow_two, if_pos rfl] using
      ⟨integrable_sq_coord_awgnNoise 1 i, integral_sq_coord_awgnNoise (by norm_num) i⟩
  · rw [if_neg h]
    exact integral_mul_coord_eq_zero_of_indep_coord j (fun z => z i) (measurable_pi_apply i)
      (fun _ _ he => he i h) (integrable_sq_coord_awgnNoise 1 i)

private theorem gaussian_coord_mean {n : ℕ} (i : Fin n) :
    Integrable (fun z : Fin n → ℝ => z i) (awgnNoise n 1) ∧
      (∫ z : Fin n → ℝ, z i ∂(awgnNoise n 1)) = 0 := by
  have h := integral_mul_coord_eq_zero_of_indep_coord (N := 1) i (fun _ => 1)
    measurable_const (fun _ _ _ => rfl) (integrable_const _)
  simpa only [one_mul] using h

theorem gaussian_linear_sq {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    Integrable (fun z : Fin n → ℝ => (b + ∑ i, a i * z i)^2) (awgnNoise n 1) ∧
      (∫ z : Fin n → ℝ, (b + ∑ i, a i * z i)^2 ∂(awgnNoise n 1)) =
        b^2 + ∑ i, a i ^ 2 := by
  let μ := awgnNoise n 1
  have hprod (i j : Fin n) :
      Integrable (fun z : Fin n → ℝ => a i * a j * (z i * z j)) μ :=
    (gaussian_coords i j).1.const_mul _
  have hlinear (i : Fin n) : Integrable (fun z : Fin n → ℝ => a i * z i) μ :=
    (gaussian_coord_mean i).1.const_mul _
  have hsum : Integrable (fun z : Fin n → ℝ => ∑ i, a i * z i) μ :=
    integrable_finsetSum _ fun i _ => hlinear i
  have hsum2 : Integrable (fun z : Fin n → ℝ => ∑ i, ∑ j, a i * a j * (z i * z j)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod i j
  have hpoly (z : Fin n → ℝ) :
      (b + ∑ i, a i * z i)^2 =
        b^2 + (2 * b) * (∑ i, a i * z i) + ∑ i, ∑ j, a i * a j * (z i * z j) := by
    rw [add_sq, pow_two (∑ i, a i * z i), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  constructor
  · simp_rw [hpoly]
    exact ((integrable_const _).add (hsum.const_mul _)).add hsum2
  · simp_rw [hpoly]
    change (∫ z, b^2 + (2 * b) * (∑ i, a i * z i) +
      ∑ i, ∑ j, a i * a j * (z i * z j) ∂μ) = _
    have hn : (∫ z, b^2 + (2 * b) * (∑ i, a i * z i) ∂μ) =
        (∫ _ : Fin n → ℝ, b^2 ∂μ) + ∫ z, (2 * b) * (∑ i, a i * z i) ∂μ :=
      integral_add (integrable_const _) (hsum.const_mul _)
    have h12 : Integrable (fun z : Fin n → ℝ => b^2 + (2 * b) * (∑ i, a i * z i)) μ :=
      (integrable_const _).add (hsum.const_mul _)
    rw [integral_add h12 hsum2, hn, integral_const, integral_const_mul,
      integral_finsetSum _ (fun i _ => hlinear i),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hprod i j)]
    have hlinear_zero (i : Fin n) : (∫ z, a i * z i ∂μ) = 0 := by
      rw [integral_const_mul]
      have he : (∫ z, z i ∂μ) = 0 := (gaussian_coord_mean i).2
      rw [he, mul_zero]
    simp only [hlinear_zero, Finset.sum_const_zero, mul_zero, add_zero,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hprod i j)]
    have hpair (j : Fin n) : (∫ z, a i * a j * (z i * z j) ∂μ) =
        if i = j then a i ^ 2 else 0 := by
      rw [integral_const_mul]
      have he : (∫ z, z i * z j ∂μ) = if i = j then 1 else 0 :=
        (gaussian_coords i j).2
      rw [he]
      by_cases h : i = j
      · subst j
        simp [pow_two]
      · simp [h]
    simp [hpair]

theorem linear_relay_noise_trace_le {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) {P : ℝ} (hP : 0 ≤ P)
    (hpow : (∫⁻ z : Fin n → ℝ, ENNReal.ofReal (∑ i, (D *ᵥ (x + z)) i ^ 2)
      ∂(awgnNoise n 1)) ≤ ENNReal.ofReal ((n : ℝ) * P)) :
    (D * D.transpose).trace ≤ (n : ℝ) * P := by
  have hm (i : Fin n) : Measurable (fun z : Fin n → ℝ => (D *ᵥ (x + z)) i) := by
    simp only [mulVec, dotProduct, Pi.add_apply]
    fun_prop
  have htrace := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hpow
  rw [Bridge.integral_sum_sq_eq_toReal_lintegral hm] at htrace
  have hform (i : Fin n) (z : Fin n → ℝ) :
      (D *ᵥ (x + z)) i = (D *ᵥ x) i + ∑ j, D i j * z j := by
    simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  simp_rw [hform] at htrace
  rw [integral_finsetSum _ (fun i _ => (gaussian_linear_sq (D i) ((D *ᵥ x) i)).1)] at htrace
  simp_rw [(gaussian_linear_sq _ _).2] at htrace
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hP)] at htrace
  change (∑ i, ∑ j, D i j * D i j) ≤ _
  simp only [← pow_two]
  exact (Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (sq_nonneg ((D *ᵥ x) i))).trans htrace

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
