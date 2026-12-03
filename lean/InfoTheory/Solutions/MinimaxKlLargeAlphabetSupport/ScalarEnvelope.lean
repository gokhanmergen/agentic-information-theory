import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.RationalEnclosures
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open scoped BigOperators
open Finset

namespace InfoTheory.Solutions.MinimaxKlLargeAlphabet

/-- A count rule with nine exceptional actions and an add-one tail. -/
def certifiedActionQ (j : ℕ) : ℚ :=
  ([0.1715, 1.167, 1.268, 1.599, 2.395, 3.404, 4.005, 4.220, 4.282] : List ℚ)[j]?.getD (j+1 : ℕ)

noncomputable def certifiedAction (j : ℕ) : ℝ := certifiedActionQ j

private def logLowerQ (x : ℚ) : ℚ := (rationalLogBounds x).1
private def logUpperQ (x : ℚ) : ℚ := (rationalLogBounds x).2

/-- Coefficients of the upper polynomial after factoring out exp(-x).
Logarithms after count 40 can be dropped since their contribution is negative. -/
private def upperCoeffQ (j : ℕ) : ℚ :=
  let correction := if j < 9 then (certifiedActionQ j - (j+1 : ℕ)) / j.factorial else 0
  match j with
  | 0 => correction
  | k+1 => correction - logLowerQ (certifiedActionQ k) / k.factorial

private def polyQ (x : ℚ) : ℚ :=
  ∑ j ∈ range 42, upperCoeffQ j * x^j

private def polyDerivQ (x : ℚ) : ℚ :=
  ∑ j ∈ range 42, upperCoeffQ j * (j : ℚ) * x^(j-1)

private def capQ (x : ℚ) : ℚ :=
  0.173 + 0.205*x - 1 - x * logUpperQ x

private def checkedInterval (l u : ℚ) : Bool :=
  let a := capQ l
  let b := capQ u
  let c := rationalExpUpper l
  let d := rationalExpUpper u
  let y := polyQ l
  let z := y + polyDerivQ l * (u-l)
  decide (a ≤ 0 ∧ b ≤ 0 ∧ y ≤ a*c ∧ y+z ≤ a*d+b*c ∧ z ≤ b*d)

private def checkCover : ℕ → ℚ → ℚ → Bool
  | 0, l, u => checkedInterval l u
  | n+1, l, u =>
    if checkedInterval l u then true
    else
      let m := (l+u)/2
      checkCover n l m && checkCover n m u

private noncomputable def upperCoeff (j : ℕ) : ℝ := upperCoeffQ j

/-- The polynomial that bounds the finite correction term of the scalar risk. -/
noncomputable def scalarCorrectionUpper (x : ℝ) : ℝ :=
  ∑ j ∈ range 42, upperCoeff j * x^j

private theorem upperCoeff_nonpos (j : ℕ) (hj : j ∈ range 42) (hj' : 2 ≤ j) :
    upperCoeff j ≤ 0 := by
  have hnum : ∀ i : Fin 42, 2 ≤ i.val → upperCoeffQ i.val ≤ 0 := by decide +kernel
  change (upperCoeffQ j : ℝ) ≤ 0
  exact_mod_cast hnum ⟨j, mem_range.mp hj⟩ hj'

private theorem scalarCorrectionUpper_le_tangent {l x : ℝ} (hl : 0 ≤ l) (hx : l ≤ x) :
    scalarCorrectionUpper x ≤
      scalarCorrectionUpper l + (∑ j ∈ range 42, upperCoeff j * (j : ℝ) * l^(j-1)) * (x-l) := by
  unfold scalarCorrectionUpper
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases hb : 2 ≤ j
  · have hp := pow_tangent_lower hl hx j
    have hc := upperCoeff_nonpos j hj hb
    have h := mul_le_mul_of_nonpos_left hp hc
    simpa only [mul_add, mul_assoc] using h
  · have hsmall : j = 0 ∨ j = 1 := by omega
    rcases hsmall with rfl | rfl
    · simp
    · simp only [pow_one, Nat.cast_one, tsub_self, pow_zero, mul_one]
      ring_nf
      exact le_rfl

private theorem capQ_cast (x : ℚ) (hx : 0 ≤ x) :
    (capQ x : ℝ) ≤ 0.173 + 0.205*(x : ℝ) - 1 - (x : ℝ) * Real.log x := by
  rcases hx.lt_or_eq with h | rfl
  · have hpos : (0 : ℝ) ≤ x := by exact_mod_cast hx
    have hlog := (rationalLogBounds_correct x h).2
    simpa [capQ, logUpperQ, Rat.cast_ofScientific] using
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hlog hpos) (0.173 + 0.205*(x : ℝ)-1))
  · norm_num [capQ]

private theorem checkedInterval_sound {l u : ℚ} (hl : 0 ≤ l) (hu : u ≤ 16) (hlt : l < u)
    (hc : checkedInterval l u = true) {x : ℝ} (hx : (l : ℝ) ≤ x) (hx' : x ≤ (u : ℝ)) :
    scalarCorrectionUpper x ≤ (0.173 + 0.205*x - 1 - x * Real.log x) * Real.exp x := by
  let v := (x - (l : ℝ)) / ((u : ℝ) - (l : ℝ))
  have hlu : (l : ℝ) < u := by exact_mod_cast hlt
  have hl' : (0 : ℝ) ≤ l := by exact_mod_cast hl
  have hu₀ : 0 ≤ u := hl.trans hlt.le
  have hu₀' : (0 : ℝ) ≤ u := by exact_mod_cast hu₀
  have hu₁ : l ≤ 16 := hlt.le.trans hu
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hlu.le)
  have hv₁ : v ≤ 1 := (div_le_one (sub_pos.mpr hlu)).mpr (sub_le_sub_right hx' _)
  have hv₀ : 0 ≤ 1-v := sub_nonneg.mpr hv₁
  have hvsum : 1-v+v = 1 := by ring
  have hvx : (1-v)*(l : ℝ) + v*(u : ℝ) = x := by
    dsimp [v]
    field_simp [sub_ne_zero.mpr hlu.ne']
    ring
  let a : ℝ := capQ l
  let b : ℝ := capQ u
  let c : ℝ := rationalExpUpper l
  let d : ℝ := rationalExpUpper u
  let y : ℝ := polyQ l
  let z : ℝ := (polyQ l + polyDerivQ l * (u-l) : ℚ)
  unfold checkedInterval at hc
  obtain ⟨ha, hb, h₀, h₁, h₂⟩ := of_decide_eq_true hc
  have hL : (1-v)*a+v*b ≤ 0 := by
    have ha' : a ≤ 0 := by change (capQ l : ℝ) ≤ 0; exact_mod_cast ha
    have hb' : b ≤ 0 := by change (capQ u : ℝ) ≤ 0; exact_mod_cast hb
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hv₀ ha')
      (mul_nonpos_of_nonneg_of_nonpos hv hb')
  have hExp : Real.exp x ≤ (1-v)*c+v*d := by
    calc
      _ ≤ (1-v)*Real.exp l + v*Real.exp u := by
        simpa only [smul_eq_mul, hvx] using
          convexOn_exp.2 (Set.mem_univ (l : ℝ)) (Set.mem_univ (u : ℝ)) hv₀ hv hvsum
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (rationalExpUpper_correct l hl hu₁) hv₀)
        (mul_le_mul_of_nonneg_left (rationalExpUpper_correct u hu₀ hu) hv)
  have hXL : x * Real.log x ≤
      (1-v) * ((l : ℝ) * Real.log l) + v * ((u : ℝ) * Real.log u) := by
    simpa only [smul_eq_mul, hvx] using
      Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hl') (Set.mem_Ici.mpr hu₀') hv₀ hv hvsum
  have hCap : (1-v)*a+v*b ≤ 0.173+0.205*x-1-x*Real.log x := by
    have hleft := mul_le_mul_of_nonneg_left (capQ_cast l hl) hv₀
    have hright := mul_le_mul_of_nonneg_left (capQ_cast u hu₀) hv
    nlinarith only [hleft, hright, hXL, hvx]
  have hTangent : scalarCorrectionUpper x ≤ (1-v)*y+v*z := by
    refine (scalarCorrectionUpper_le_tangent hl' hx).trans_eq ?_
    have hstep : x - l = v * ((u : ℝ) - l) := by linarith only [hvx]
    have hY : y = scalarCorrectionUpper l := by
      simp [y, polyQ, scalarCorrectionUpper, upperCoeff]
    have hZ : z = y + (∑ j ∈ range 42, upperCoeff j * (j : ℝ) * (l : ℝ)^(j-1)) *
        ((u : ℝ)-l) := by simp [z, y, polyDerivQ, upperCoeff]
    rw [hZ, hY, hstep]
    ring
  have hProduct : (1-v)*y+v*z ≤ ((1-v)*a+v*b) * ((1-v)*c+v*d) :=
    chordProduct_ge_affine hv hv₁
      (by dsimp only [y, a, c]; exact_mod_cast h₀)
      (by dsimp only [y, z, a, b, c, d]; exact_mod_cast h₁)
      (by dsimp only [z, b, d]; exact_mod_cast h₂)
  exact (hTangent.trans hProduct).trans
    ((mul_le_mul_of_nonpos_left hExp hL).trans
      (mul_le_mul_of_nonneg_right hCap (Real.exp_nonneg _)))

private theorem checkCover_sound (budget : ℕ) {l u : ℚ} (hl : 0 ≤ l) (hu : u ≤ 16)
    (hlt : l < u) (hc : checkCover budget l u = true)
    {x : ℝ} (hx : (l : ℝ) ≤ x) (hx' : x ≤ (u : ℝ)) :
    scalarCorrectionUpper x ≤ (0.173 + 0.205*x - 1 - x * Real.log x) * Real.exp x := by
  induction budget generalizing l u with
  | zero => exact checkedInterval_sound hl hu hlt hc hx hx'
  | succ n ih =>
    by_cases hcheck : checkedInterval l u = true
    · exact checkedInterval_sound hl hu hlt hcheck hx hx'
    · have hsplit := Bool.and_eq_true_iff.mp (by simpa [checkCover, hcheck] using hc :
          (checkCover n l ((l+u)/2) && checkCover n ((l+u)/2) u) = true)
      by_cases hm : x ≤ (((l+u)/2 : ℚ) : ℝ)
      · exact ih hl (by linarith) (by linarith) hsplit.1 hx hm
      · exact ih (by linarith) hu (by linarith) hsplit.2 (le_of_not_ge hm) hx'

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checkedCoverCertificate : checkCover 12 0 16 = true := by decide +kernel

/-- Certified polynomial upper envelope on the compact intensity interval. -/
theorem scalarCorrectionUpper_envelope {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 16) :
    scalarCorrectionUpper x ≤ (0.173 + 0.205*x - 1 - x * Real.log x) * Real.exp x :=
  checkCover_sound 12 (by norm_num) (by norm_num) (by norm_num)
    checkedCoverCertificate (by exact_mod_cast hx) (by exact_mod_cast hx')

end InfoTheory.Solutions.MinimaxKlLargeAlphabet
