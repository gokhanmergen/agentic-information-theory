import Cascade.Reduction

/-!
# Discharging `H_η`: the quantization error of the main grid

`eta_bound` proves the hypothesis `H_η` of `not_statement_of_gaussian_facts`:

  `E[(X - cΔ(qΔ X))²] ≤ 10⁻⁵` for `X ~ N(0, 1)`,

where `qΔ` is the nearest-point quantizer onto `{(k - 1800)/200}` with clamping to `[-9, 9]`.

Proof. Pointwise (`sq_err_le`), `(x - cΔ(qΔ x))² ≤ 1/160000 + 81 e^{-81} (e^{9x} + e^{-9x})`:
inside the range the error is at most half a step; outside it the error is at most `|x|`, and
`x² ≤ 81 e^{9|x| - 81}` for `|x| ≥ 9` (from `e^z ≥ 1 + z + z²/2`). Integrating with the Gaussian
moment generating function `E e^{±9X} = e^{81/2}` (`mgf_fun_id_gaussianReal`) gives
`1/160000 + 162 e^{-81/2} ≤ 10⁻⁵`, using `e^{81/2} ≥ (81/2)⁸/8!`.

`not_statement_of_gaussian_converse_and_witness : H_G → H_W → ¬ Statement` is the resulting
two-hypothesis reduction.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.CascadeDisproof

open InfoTheory InfoTheory.Problems.CascadeRateDistortionSideInfo

/-- The three regimes of the clamped nearest-point quantizer. -/
theorem gridQ_cases {h : ℝ} (hh : 0 < h) (M : ℕ) (x : ℝ) :
    |x - gridPt h M (gridQ h M x)| ≤ h / 2 ∨
      (x < -(M : ℝ) * h ∧ gridPt h M (gridQ h M x) = -(M : ℝ) * h) ∨
      ((M : ℝ) * h < x ∧ gridPt h M (gridQ h M x) = (M : ℝ) * h) := by
  set k : ℤ := ⌊x / h + 1 / 2⌋ with hk
  have hk1 : (k : ℝ) ≤ x / h + 1 / 2 := Int.floor_le _
  have hk2 : x / h + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  set n : ℕ := (gridQ h M x : ℕ) with hn
  have hnval : n = min (2 * M) (Int.toNat (k + M)) := rfl
  have hpt : gridPt h M (gridQ h M x) = ((n : ℝ) - M) * h := rfl
  rw [hpt]
  have hxh : x = (x / h) * h := by field_simp
  rcases lt_or_ge (k + (M : ℤ)) 0 with hlt | hge
  · -- below the range
    have hn0 : n = 0 := by omega
    right; left
    refine ⟨?_, by rw [hn0]; simp⟩
    have hkle : (k : ℝ) ≤ -(M : ℝ) - 1 := by
      have : k ≤ -(M : ℤ) - 1 := by omega
      exact_mod_cast this
    have : x / h < -(M : ℝ) := by linarith
    rw [hxh]
    nlinarith
  · rcases le_or_gt (k + (M : ℤ)) (2 * M) with hle | hgt
    · -- inside the range
      left
      have hnz : (n : ℤ) = k + M := by omega
      have hnr : (n : ℝ) = (k : ℝ) + M := by exact_mod_cast hnz
      rw [hnr, abs_le]
      have e : x - ((k : ℝ) + M - M) * h = (x / h - k) * h := by field_simp; ring
      rw [e]
      constructor <;> nlinarith
    · -- above the range
      have hn2 : n = 2 * M := by omega
      right; right
      refine ⟨?_, by rw [hn2]; push_cast; ring⟩
      have hkge : (M : ℝ) + 1 ≤ (k : ℝ) := by
        have : (M : ℤ) + 1 ≤ k := by omega
        exact_mod_cast this
      have : (M : ℝ) < x / h := by linarith
      rw [hxh]
      nlinarith

/-- `y² ≤ 81 e^{9y - 81}` for `y ≥ 9`. -/
theorem sq_le_exp_of_ge_nine {y : ℝ} (hy : 9 ≤ y) : y ^ 2 ≤ 81 * Real.exp (9 * y - 81) := by
  have hz : 0 ≤ 9 * y - 81 := by linarith
  have h := Real.quadratic_le_exp_of_nonneg hz
  nlinarith

/-- Pointwise bound on the squared quantization error of the main grid. -/
theorem sq_err_le (x : ℝ) :
    (x - cΔ (qΔ x)) ^ 2 ≤
      1 / 160000 + 81 * Real.exp (-81) * (Real.exp (9 * x) + Real.exp (-9 * x)) := by
  have hpos : 0 ≤ 81 * Real.exp (-81) * (Real.exp (9 * x) + Real.exp (-9 * x)) := by positivity
  have e1 : 81 * Real.exp (9 * x - 81) = 81 * Real.exp (-81) * Real.exp (9 * x) := by
    rw [sub_eq_add_neg, Real.exp_add]; ring
  have e2 : 81 * Real.exp (-9 * x - 81) = 81 * Real.exp (-81) * Real.exp (-9 * x) := by
    rw [sub_eq_add_neg, Real.exp_add]; ring
  have hE1 : 0 ≤ 81 * Real.exp (-81) * Real.exp (9 * x) := by positivity
  have hE2 : 0 ≤ 81 * Real.exp (-81) * Real.exp (-9 * x) := by positivity
  rcases gridQ_cases (by norm_num : (0 : ℝ) < 1 / 200) 1800 x with h | ⟨hx, hc⟩ | ⟨hx, hc⟩
  · have : (x - cΔ (qΔ x)) ^ 2 ≤ (1 / 200 / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith
  · -- `x < -9`, `cΔ = -9`
    have hc' : cΔ (qΔ x) = -9 := by
      show gridPt (1 / 200) 1800 (gridQ (1 / 200) 1800 x) = -9
      rw [hc]; norm_num
    have hx' : x < -9 := by norm_num at hx; linarith
    have h1 : (x - cΔ (qΔ x)) ^ 2 ≤ x ^ 2 := by rw [hc']; nlinarith
    have h2 : (-x) ^ 2 ≤ 81 * Real.exp (9 * (-x) - 81) := sq_le_exp_of_ge_nine (by linarith)
    have h3 : 9 * (-x) - 81 = -9 * x - 81 := by ring
    rw [h3, e2, neg_sq] at h2
    nlinarith
  · -- `x > 9`, `cΔ = 9`
    have hc' : cΔ (qΔ x) = 9 := by
      show gridPt (1 / 200) 1800 (gridQ (1 / 200) 1800 x) = 9
      rw [hc]; norm_num
    have hx' : 9 < x := by norm_num at hx; linarith
    have h1 : (x - cΔ (qΔ x)) ^ 2 ≤ x ^ 2 := by rw [hc']; nlinarith
    have h2 : x ^ 2 ≤ 81 * Real.exp (9 * x - 81) := sq_le_exp_of_ge_nine hx'.le
    rw [e1] at h2
    nlinarith

/-- `E[e^{tX}] = e^{t²/2}` for `X ~ N(0, 1)`, as a lower integral. -/
theorem lintegral_exp_gaussian (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (t ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  congr 1
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  simp only [mgf] at h
  rw [h]
  congr 1
  push_cast
  ring

/-- `162 e^{-81/2} ≤ 10⁻⁵ - 1/160000`. -/
theorem tail_numeric : 162 * Real.exp (-(81 / 2)) ≤ 1 / 100000 - 1 / 160000 := by
  have h := Real.pow_div_factorial_le_exp (x := (81 / 2 : ℝ)) (by norm_num) 8
  have hf : ((81 / 2 : ℝ) ^ 8 / (Nat.factorial 8 : ℝ)) = 81 ^ 8 / (2 ^ 8 * 40320) := by
    norm_num [Nat.factorial]
  rw [hf] at h
  have hpos : 0 < Real.exp (81 / 2) := Real.exp_pos _
  rw [Real.exp_neg, mul_inv_le_iff₀ hpos]
  linarith

/-- **`H_η` holds.** -/
theorem eta_bound :
    ∫⁻ x, ENNReal.ofReal ((x - cΔ (qΔ x)) ^ 2) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (1 / 100000) := by
  have hmeas9 : ∀ t : ℝ, Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (t * x)) :=
    fun t => ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      measurable_id))
  calc ∫⁻ x, ENNReal.ofReal ((x - cΔ (qΔ x)) ^ 2) ∂(gaussianReal 0 1)
      ≤ ∫⁻ x, (ENNReal.ofReal (1 / 160000) + ENNReal.ofReal (81 * Real.exp (-81)) *
          (ENNReal.ofReal (Real.exp (9 * x)) + ENNReal.ofReal (Real.exp (-9 * x))))
          ∂(gaussianReal 0 1) := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (sq_err_le x)
    _ = ENNReal.ofReal (1 / 160000) + ENNReal.ofReal (81 * Real.exp (-81)) *
          (ENNReal.ofReal (Real.exp (81 / 2)) + ENNReal.ofReal (Real.exp (81 / 2))) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (show Measurable fun a : ℝ => ENNReal.ofReal (Real.exp (9 * a)) +
            ENNReal.ofReal (Real.exp (-9 * a)) from (hmeas9 9).add (hmeas9 (-9))),
          lintegral_add_left (hmeas9 9),
          lintegral_exp_gaussian, lintegral_exp_gaussian]
        norm_num
    _ = ENNReal.ofReal (1 / 160000 + 162 * Real.exp (-(81 / 2))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
        congr 1
        have : Real.exp (-81) * Real.exp (81 / 2) = Real.exp (-(81 / 2)) := by
          rw [← Real.exp_add]; norm_num
        nlinarith [this]
    _ ≤ ENNReal.ofReal (1 / 100000) := by
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [tail_numeric]

/-- **Two-hypothesis reduction.** The Gaussian operational converse (gemini Claim 2) and the paper
    witness bounds (gemini Claim 3) refute the frozen statement. -/
theorem not_statement_of_gaussian_converse_and_witness
    (H_G : RealCascadeConverse gaussPairLaw gaussPhi)
    (H_W : ∃ (δ : ℝ) (Mδ : ℕ),
      (∑ x, ∑ y, ∑ u, quantSource.pmf (x, y) * (paperW δ Mδ x).pmf u *
          (sqDist cΔ).dist x (paperG δ Mδ u y) ≤ 2545 / 10000) ∧
      condMutualInfo ((witnessDist quantSource (paperW δ Mδ) (paperG δ Mδ)).map
          (fun t => (t.1, t.2.2.1, t.2.1))) ≤ 504 / 1000 ∧
      mutualInfo ((witnessDist quantSource (paperW δ Mδ) (paperG δ Mδ)).map
          (fun t => ((t.1, t.2.1), t.2.2.2))) ≤ 1296 / 1000) :
    ¬ Statement :=
  not_statement_of_gaussian_facts H_G eta_bound H_W

end InfoTheory.CascadeDisproof

#print axioms InfoTheory.CascadeDisproof.eta_bound
#print axioms InfoTheory.CascadeDisproof.not_statement_of_gaussian_converse_and_witness
