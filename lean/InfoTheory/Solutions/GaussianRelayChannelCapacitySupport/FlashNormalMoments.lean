import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FlashLaws

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

private theorem pair_linear_map {m : ℝ × ℝ} (a b : ℝ) :
    (normalPair m).map (fun y => a * y.1 + b * y.2) =
      gaussianReal (a * m.1 + b * m.2) ((a^2).toNNReal + (b^2).toNNReal) := by
  have hX : HasLaw (fun y : ℝ × ℝ => a * y.1) (gaussianReal (a * m.1) (a^2).toNNReal)
      (normalPair m) := by
    refine ⟨(by fun_prop : Measurable (fun y : ℝ × ℝ => a * y.1)).aemeasurable, ?_⟩
    unfold normalPair
    change ((gaussianReal m.1 1).prod (gaussianReal m.2 1)).map ((a * ·) ∘ Prod.fst) = _
    rw [← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, gaussianReal_map_const_mul, mul_one]
    congr 1
    apply NNReal.eq
    exact (Real.coe_toNNReal _ (sq_nonneg _)).symm
  have hY : HasLaw (fun y : ℝ × ℝ => b * y.2) (gaussianReal (b * m.2) (b^2).toNNReal)
      (normalPair m) := by
    refine ⟨(by fun_prop : Measurable (fun y : ℝ × ℝ => b * y.2)).aemeasurable, ?_⟩
    unfold normalPair
    change ((gaussianReal m.1 1).prod (gaussianReal m.2 1)).map ((b * ·) ∘ Prod.snd) = _
    rw [← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, gaussianReal_map_const_mul, mul_one]
    congr 1
    apply NNReal.eq
    exact (Real.coe_toNNReal _ (sq_nonneg _)).symm
  have hIndep : IndepFun (fun y : ℝ × ℝ => a * y.1) (fun y => b * y.2) (normalPair m) :=
    indepFun_prod (X := (a * ·)) (Y := (b * ·)) (by fun_prop) (by fun_prop)
  exact gaussianReal_add_gaussianReal_of_indepFun hIndep hX hY

/-- Under its own branch law, the log density ratio is a scalar Gaussian. -/
theorem branch_log_map (x : ℝ × ℝ) :
    (normalPair x).map (fun y => Real.log (shiftedRatio x y)) =
      (gaussianReal 0 1).map (fun z => (x.1^2 + x.2^2) / 2 + Real.sqrt (x.1^2 + x.2^2) * z) := by
  let S := x.1^2 + x.2^2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  simp only [shiftedRatio, Real.log_exp]
  change (normalPair x).map ((fun y => y - S / 2) ∘ (fun y => x.1*y.1 + x.2*y.2)) =
    (gaussianReal 0 1).map ((fun z => S/2 + z) ∘ (fun z => Real.sqrt S * z))
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), pair_linear_map,
    gaussianReal_map_const_mul, gaussianReal_map_const_add, mul_zero, mul_one, zero_add,
    show (fun y => y - S/2) = (fun y => y + -(S/2)) by funext y; ring,
    gaussianReal_map_add_const]
  have he : (x.1^2).toNNReal + (x.2^2).toNNReal = S.toNNReal := by
    rw [Real.toNNReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [he]
  congr 1
  · unfold S
    ring
  · apply NNReal.eq
    exact (Real.coe_toNNReal _ hS).trans (Real.sq_sqrt hS).symm

theorem normalPair_exp_second (m : ℝ × ℝ) (t : ℝ) :
    Integrable (fun y => Real.exp (t*y.2 - t^2/2)) (normalPair m) ∧
      (∫ y, Real.exp (t*y.2 - t^2/2) ∂(normalPair m)) = Real.exp (t * m.2) := by
  let μ := gaussianReal m.2 1
  have hmap : (normalPair m).map Prod.snd = μ := by
    simp [normalPair, μ]
  have hfun : (fun z : ℝ => Real.exp (t*z-t^2/2)) =
      (fun z => Real.exp (-t^2/2) * Real.exp (t*z)) := by
    funext z
    rw [← Real.exp_add]
    congr 1
    ring
  have hmeas : Measurable (fun z : ℝ => Real.exp (t*z-t^2/2)) := by fun_prop
  have hi : Integrable (fun z : ℝ => Real.exp (t*z-t^2/2)) μ := by
    rw [hfun]
    exact (integrable_exp_mul_gaussianReal t).const_mul _
  constructor
  · have hi' := hmap.symm ▸ hi
    exact hi'.comp_measurable measurable_snd
  · rw [← integral_map measurable_snd.aemeasurable hmeas.aestronglyMeasurable, hmap,
      hfun, integral_const_mul]
    change Real.exp (-t^2/2) * mgf id μ t = _
    simp only [μ, mgf_id_gaussianReal, NNReal.coe_one, one_mul, ← Real.exp_add]
    congr 1
    ring

theorem std_integrable_abs : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) := by
  simpa only [Real.norm_eq_abs, id_eq] using (memLp_one_iff_integrable.1
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1)).norm

theorem std_abs_expectation_le : (∫ z : ℝ, |z| ∂(gaussianReal 0 1)) ≤ 1 := by
  let μ := gaussianReal 0 1
  have hi : Integrable (fun z : ℝ => z^2) μ := (memLp_id_gaussianReal 2).integrable_sq
  have hI : (∫ z : ℝ, z^2 ∂μ) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
    simpa only [sub_zero, NNReal.coe_one, μ] using h
  calc
    _ ≤ ∫ z : ℝ, (z^2 + 1)/2 ∂μ :=
      integral_mono std_integrable_abs ((hi.add (integrable_const _)).div_const _)
        (fun z => by nlinarith only [sq_nonneg (|z|-1), sq_abs z])
    _ = _ := by rw [integral_div, integral_add hi (integrable_const _), integral_const, hI]; simp [μ]

theorem std_positive_excess {s : ℝ} :
    (∫ z : ℝ, max 0 (z-s) ∂(gaussianReal 0 1)) = normalExcess s := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  have hp (z : ℝ) : gaussianPDFReal 0 1 z * max 0 (z-s) =
      (Ioi s).indicator (fun z => (z-s) * gaussianPDFReal 0 1 z) z := by
    by_cases h : s < z
    · rw [max_eq_right (sub_nonneg.mpr h.le), indicator_of_mem h, mul_comm]
    · have h' : z ∉ Ioi s := h
      rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h)), mul_zero, indicator_of_notMem h']
  simp_rw [hp]
  exact integral_indicator measurableSet_Ioi

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
