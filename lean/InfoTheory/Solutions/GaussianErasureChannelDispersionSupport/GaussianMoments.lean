import InfoTheory.Problems.GaussianErasureChannelDispersion

namespace InfoTheory.Solutions.GaussianErasureChannelDispersion

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InfoTheory.Problems.GaussianErasureChannelDispersion

/-- Second moment of a centered Gaussian, in the raw-moment convention. -/
theorem centeredGaussian_secondMoment (v : ℝ≥0) :
    (∫ x, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  have hv := variance_eq_integral (μ := gaussianReal 0 v)
    (X := fun x : ℝ => x) measurable_id.aemeasurable
  simpa only [integral_id_gaussianReal, sub_zero] using hv.symm.trans h

/-- Fourth moment of a centered Gaussian, from its moment generating function. -/
theorem centeredGaussian_fourthMoment (v : ℝ≥0) :
    (∫ x, x ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  let r : ℝ := v
  let e : ℝ → ℝ := fun t => Real.exp (r * t ^ 2 / 2)
  have he (t : ℝ) : HasDerivAt e (r * t * e t) t := by
    dsimp [e]
    convert ((((hasDerivAt_id t).fun_pow 2).const_mul r).div_const 2).exp using 1
    · rfl
    · simp [id]
      ring
  have hm (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) :
      deriv (fun t => f t * e t) = fun t => (f' t + f t * (r * t)) * e t := by
    funext t
    rw [((hf t).fun_mul (he t)).deriv]
    ring
  have h1 : deriv e = fun t => r * t * e t := funext fun t => (he t).deriv
  have h2 : deriv (fun t => r * t * e t) = fun t => (r + r ^ 2 * t ^ 2) * e t := by
    rw [hm (fun t => r * t) (fun _ => r) (fun t => by simpa using (hasDerivAt_id t).const_mul r)]
    funext t
    ring
  have h3 : deriv (fun t => (r + r ^ 2 * t ^ 2) * e t) =
      fun t => (3 * r ^ 2 * t + r ^ 3 * t ^ 3) * e t := by
    rw [hm (fun t => r + r ^ 2 * t ^ 2) (fun t => r ^ 2 * (2 * t)) (fun t => by
      simpa using ((hasDerivAt_id t).fun_pow 2 |>.const_mul (r ^ 2)).const_add r)]
    funext t
    ring
  have h4 : deriv (fun t => (3 * r ^ 2 * t + r ^ 3 * t ^ 3) * e t) =
      fun t => (3 * r ^ 2 + 6 * r ^ 3 * t ^ 2 + r ^ 4 * t ^ 4) * e t := by
    rw [hm (fun t => 3 * r ^ 2 * t + r ^ 3 * t ^ 3)
        (fun t => 3 * r ^ 2 + r ^ 3 * (3 * t ^ 2)) (fun t => by
      convert ((hasDerivAt_id t).const_mul (3 * r ^ 2)).add
        ((hasDerivAt_id t).fun_pow 3 |>.const_mul (r ^ 3)) using 1
      · rfl
      · simp [id])]
    funext t
    ring
  have hv := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v)
    (by simp) 4
  simp only [Pi.pow_apply] at hv
  rw [← hv, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  change iteratedDeriv 4 e 0 = _
  have hi : iteratedDeriv 4 e = deriv (deriv (deriv (deriv e))) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ,
        show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
        show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hi, h1, h2, h3, h4]
  simp [e, r]

/-- The variance polynomial for one channel use against the Gaussian output
reference, evaluated at a deterministic signal point. -/
noncomputable def gecVariancePolynomial (P x : ℝ) : ℝ :=
  gecShellDispersion P +
    (1 / (2 * (1 + P) ^ 2) + Real.log (1 + P) / (8 * (1 + P))) * (x ^ 2 - P) +
    (x ^ 2 - P) ^ 2 / (16 * (1 + P) ^ 2)

theorem gecVariancePolynomial_eq (P x : ℝ) (hP : 0 < P) :
    gecVariancePolynomial P x =
      (x ^ 2 + P ^ 2 / 2) / (2 * (1 + P) ^ 2) +
      (Real.log (1 + P) / 2 + (x ^ 2 - P) / (2 * (1 + P))) ^ 2 / 4 := by
  unfold gecVariancePolynomial gecShellDispersion
  have hs : 1 + P ≠ 0 := by positivity
  field_simp
  ring

theorem gecVariancePolynomial_at_shell (P : ℝ) (hP : 0 ≤ P) :
    gecVariancePolynomial P (Real.sqrt P) = gecShellDispersion P := by
  simp [gecVariancePolynomial, Real.sq_sqrt hP]

/-- The variance of the conditional active mean adds a positive term when
averaging the variance polynomial over a centered Gaussian input. -/
theorem gaussian_averaged_variance_polynomial (P : ℝ≥0) :
    (∫ x, gecVariancePolynomial (P : ℝ) x ∂gaussianReal 0 P) =
      gecShellDispersion (P : ℝ) + (P : ℝ) ^ 2 / (8 * (1 + (P : ℝ)) ^ 2) := by
  let μ := gaussianReal 0 P
  have h2 : Integrable (fun x : ℝ => x ^ 2) μ := by
    exact integrable_pow_of_mem_interior_integrableExpSet (by simp [μ]) 2
  have h4 : Integrable (fun x : ℝ => x ^ 4) μ := by
    exact integrable_pow_of_mem_interior_integrableExpSet (by simp [μ]) 4
  have hcenter : Integrable (fun x : ℝ => x ^ 2 - (P : ℝ)) μ :=
    h2.sub (integrable_const _)
  have hcenterSq : (fun x : ℝ => (x ^ 2 - (P : ℝ)) ^ 2) =
      fun x => (x ^ 4 - (2 * (P : ℝ)) * x ^ 2) + (P : ℝ) ^ 2 := by
    funext x
    ring
  have hintSq : Integrable (fun x : ℝ => (x ^ 2 - (P : ℝ)) ^ 2) μ := by
    rw [hcenterSq]
    exact (h4.sub (h2.const_mul _)).add (integrable_const _)
  have hmean : (∫ x, x ^ 2 - (P : ℝ) ∂μ) = 0 := by
    calc
      _ = (∫ x, x ^ 2 ∂μ) - (∫ _ : ℝ, (P : ℝ) ∂μ) := integral_sub h2 (integrable_const _)
      _ = 0 := by simp [μ, centeredGaussian_secondMoment]
  have hmeanSq : (∫ x, (x ^ 2 - (P : ℝ)) ^ 2 ∂μ) = 2 * (P : ℝ) ^ 2 := by
    rw [hcenterSq]
    calc
      _ = (∫ x, x ^ 4 - (2 * (P : ℝ)) * x ^ 2 ∂μ) +
            (∫ _ : ℝ, (P : ℝ) ^ 2 ∂μ) :=
        integral_add (h4.sub (h2.const_mul _)) (integrable_const _)
      _ = (∫ x, x ^ 4 ∂μ) - (∫ x, (2 * (P : ℝ)) * x ^ 2 ∂μ) +
            (∫ _ : ℝ, (P : ℝ) ^ 2 ∂μ) := by
        rw [show (∫ x, x ^ 4 - (2 * (P : ℝ)) * x ^ 2 ∂μ) =
          (∫ x, x ^ 4 ∂μ) - (∫ x, (2 * (P : ℝ)) * x ^ 2 ∂μ) from
          integral_sub h4 (h2.const_mul _)]
      _ = _ := by
        simp [μ, centeredGaussian_secondMoment, centeredGaussian_fourthMoment, integral_const_mul]
        ring
  let a := 1 / (2 * (1 + (P : ℝ)) ^ 2) + Real.log (1 + (P : ℝ)) / (8 * (1 + (P : ℝ)))
  let d := 16 * (1 + (P : ℝ)) ^ 2
  let c := gecShellDispersion (P : ℝ)
  change (∫ x, (c + a * (x ^ 2 - (P : ℝ))) + (x ^ 2 - (P : ℝ)) ^ 2 / d ∂μ) = _
  calc
    _ = (∫ x, c + a * (x ^ 2 - (P : ℝ)) ∂μ) +
          (∫ x, (x ^ 2 - (P : ℝ)) ^ 2 / d ∂μ) :=
      integral_add ((integrable_const _).add (hcenter.const_mul _)) (hintSq.div_const _)
    _ = c + (2 * (P : ℝ) ^ 2) / d := by
      have hsum : (∫ x, c + a * (x ^ 2 - (P : ℝ)) ∂μ) =
          (∫ _ : ℝ, c ∂μ) + (∫ x, a * (x ^ 2 - (P : ℝ)) ∂μ) :=
        integral_add (integrable_const _) (hcenter.const_mul _)
      rw [hsum]
      simp only [integral_const, integral_const_mul, integral_div, hmean, hmeanSq,
        mul_zero, add_zero]
      simp [Measure.real_def, μ]
    _ = _ := by
      have hs : (1 + (P : ℝ)) ≠ 0 := by positivity
      dsimp [c, d]
      field_simp
      ring

theorem gaussian_averaged_variance_polynomial_strict (P : ℝ≥0) (hP : 0 < P) :
    gecShellDispersion (P : ℝ) <
      ∫ x, gecVariancePolynomial (P : ℝ) x ∂gaussianReal 0 P := by
  rw [gaussian_averaged_variance_polynomial]
  have h : 0 < (P : ℝ) ^ 2 / (8 * (1 + (P : ℝ)) ^ 2) := by positivity
  linarith

run_cmd do
  for decl in [``centeredGaussian_secondMoment, ``centeredGaussian_fourthMoment,
      ``gecVariancePolynomial_eq, ``gecVariancePolynomial_at_shell,
      ``gaussian_averaged_variance_polynomial, ``gaussian_averaged_variance_polynomial_strict] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.GaussianErasureChannelDispersion
