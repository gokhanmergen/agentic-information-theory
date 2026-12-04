import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.ControlledTangentProductExp

/-! Uniform error bounds for equal-step products with quadratic local error. -/

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

section BanachAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private theorem hasSum_norm_exp_bound_series (x : ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * x ^ n) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [smul_eq_mul] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)

/-- The quadratic remainder bound follows by comparing the exponential series term by term. -/
theorem norm_exp_sub_one_sub_self_le (x : A) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  let F (n : ℕ) : A := ((n.factorial : ℝ)⁻¹) • x ^ n
  have hF : HasSum F (NormedSpace.exp x) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have htail : HasSum (fun n : ℕ => F (n + 2)) (NormedSpace.exp x - 1 - x) := by
    have hfirst : (∑ i ∈ Finset.range 2, F i) = 1 + x := by
      simp [F, Finset.sum_range_succ, Nat.factorial]
    rw [sub_sub, ← hfirst, hasSum_nat_add_iff' 2]
    exact hF
  have hnorm : Summable fun n : ℕ => ‖F (n + 2)‖ :=
    (summable_nat_add_iff 2).2 (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x)
  let U (n : ℕ) : ℝ := ‖x‖ ^ 2 * (((n.factorial : ℝ)⁻¹) * ‖x‖ ^ n)
  have hU : HasSum U (‖x‖ ^ 2 * Real.exp ‖x‖) :=
    (hasSum_norm_exp_bound_series ‖x‖).mul_left _
  rw [← htail.tsum_eq, ← hU.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun n => ?_) hU.summable)
  dsimp [F, U]
  have hInv :
      (((n + 2).factorial : ℝ)⁻¹) ≤ (n.factorial : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2))
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (((n + 2).factorial : ℝ)⁻¹) * ‖x‖ ^ (n + 2) :=
      mul_le_mul_of_nonneg_left (norm_pow_le' _ (by omega)) (by positivity)
    _ ≤ ((n.factorial : ℝ)⁻¹) * ‖x‖ ^ (n + 2) :=
      mul_le_mul_of_nonneg_right hInv (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- A bound on the exponential by the scalar exponential of the operator norm. -/
theorem norm_banach_exp_le (h₁ : ‖(1 : A)‖ ≤ 1) (x : A) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  rw [← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).tsum_eq,
    ← (hasSum_norm_exp_bound_series ‖x‖).tsum_eq]
  have h := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x
  refine (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (fun n => ?_)
    (hasSum_norm_exp_bound_series ‖x‖).summable)
  cases n with
  | zero => simpa using h₁
  | succ n =>
    simpa only [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ((n + 1).factorial : ℝ)⁻¹)]
      using mul_le_mul_of_nonneg_left (norm_pow_le' x n.succ_pos)
        (by positivity : 0 ≤ ((n + 1).factorial : ℝ)⁻¹)

/-- If a step has quadratic local error, time (t) divided into (m) steps has the displayed
inverse-step-count error. The same estimate applies to a frequency family with a common bound. -/
theorem norm_step_pow_sub_exp_le_of_quadratic (h₁ : ‖(1 : A)‖ ≤ 1) {K G : A}
    {C B t : ℝ} {m : ℕ} (hm : 0 < m) (ht : 0 ≤ t) (hsmall : t / m ≤ 1)
    (hC : ‖G‖ ≤ C) (hB : 0 ≤ B)
    (hK : ‖K - 1 - (t / m) • G‖ ≤ B * (t / m) ^ 2) :
    ‖K ^ m - NormedSpace.exp (t • G)‖ ≤
      (B + C ^ 2 * Real.exp C) * t ^ 2 * Real.exp ((C + B) * t) / m := by
  let h : ℝ := t / m
  have hh : 0 ≤ h := div_nonneg ht (Nat.cast_nonneg m)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans hC
  have hStep : (m : ℝ) * h = t := by
    dsimp [h]
    rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  have hGnorm : ‖h • G‖ ≤ h * C := by
    rw [norm_smul, Real.norm_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left hC hh
  have hGnorm' : ‖h • G‖ ≤ C :=
    hGnorm.trans (mul_le_of_le_one_left hC₀ hsmall)
  have hExp := norm_exp_sub_one_sub_self_le (h • G)
  have hErr : ‖K - NormedSpace.exp (h • G)‖ ≤ (B + C ^ 2 * Real.exp C) * h ^ 2 := calc
    _ = ‖(K - 1 - h • G) - (NormedSpace.exp (h • G) - 1 - h • G)‖ := by
      congr 1
      abel
    _ ≤ ‖K - 1 - h • G‖ + ‖NormedSpace.exp (h • G) - 1 - h • G‖ := norm_sub_le _ _
    _ ≤ B * h ^ 2 + (h * C) ^ 2 * Real.exp C := by
      exact add_le_add hK (hExp.trans
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hGnorm 2)
          (Real.exp_le_exp.mpr hGnorm') (Real.exp_pos _).le (sq_nonneg _)))
    _ = _ := by ring
  have hNormK : ‖K‖ ≤ Real.exp ((C + B) * h) := calc
    _ = ‖(K - 1 - h • G) + (1 + h • G)‖ := by congr 1; abel
    _ ≤ ‖K - 1 - h • G‖ + (‖(1 : A)‖ + ‖h • G‖) :=
      (norm_add_le _ _).trans (add_le_add (le_refl _) (norm_add_le _ _))
    _ ≤ B * h ^ 2 + (1 + h * C) := add_le_add hK (add_le_add h₁ hGnorm)
    _ ≤ (C + B) * h + 1 := by
      have hh₂ := mul_le_mul_of_nonneg_right hsmall hh
      nlinarith [mul_le_mul_of_nonneg_left hh₂ hB]
    _ ≤ _ := Real.add_one_le_exp _
  have hNormExp : ‖NormedSpace.exp (h • G)‖ ≤ Real.exp ((C + B) * h) :=
    (norm_banach_exp_le h₁ _).trans (Real.exp_le_exp.mpr
      (hGnorm.trans (by nlinarith [mul_nonneg hB hh])))
  have hpowE : (NormedSpace.exp (h • G)) ^ m = NormedSpace.exp (t • G) := by
    letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hStep]
  have hpowR : Real.exp ((C + B) * h) ^ m = Real.exp ((C + B) * t) := by
    rw [← Real.exp_nat_mul, mul_left_comm, hStep]
  rw [← hpowE]
  have hc : 1 ≤ Real.exp ((C + B) * h) :=
    Real.one_le_exp (mul_nonneg (add_nonneg hC₀ hB) hh)
  calc
    _ ≤ (m : ℝ) * ‖K - NormedSpace.exp (h • G)‖ * Real.exp ((C + B) * h) ^ m :=
      norm_pow_sub_pow_le_of_bound h₁ hc hNormK hNormExp m
    _ ≤ (m : ℝ) * ((B + C ^ 2 * Real.exp C) * h ^ 2) *
        Real.exp ((C + B) * h) ^ m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hErr (Nat.cast_nonneg _))
        (by positivity)
    _ = _ := by
      rw [hpowR]
      dsimp [h]
      have hm₀ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp [hm₀] <;> ring

end BanachAlgebra

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.norm_exp_sub_one_sub_self_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.norm_banach_exp_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.norm_step_pow_sub_exp_le_of_quadratic] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
