import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.RationalEnclosures
import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.PoissonTransfer
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open scoped BigOperators
open Finset

namespace InfoTheory.Solutions.MinimaxKlLargeAlphabet

open InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport

/-- A count rule with nine exceptional actions and an add-one tail. -/
def certifiedActionQ (j : ℕ) : ℚ :=
  ([0.1715, 1.167, 1.268, 1.599, 2.395, 3.404, 4.005, 4.220, 4.282] : List ℚ)[j]?.getD (j+1 : ℕ)

noncomputable def certifiedAction (j : ℕ) : ℝ := certifiedActionQ j

private def logLowerQ (x : ℚ) : ℚ := (rationalLogBounds x).1
private def logUpperQ (x : ℚ) : ℚ := (rationalLogBounds x).2

/-- Coefficients of the upper polynomial after factoring out exp(-x).
Logarithms after count 40 can be dropped since their contribution is negative. -/
private def actionDeltaQ (j : ℕ) : ℚ :=
  if j < 9 then (certifiedActionQ j - (j+1 : ℕ)) / j.factorial else 0

private def upperCoeffQ (j : ℕ) : ℚ :=
  match j with
  | 0 => actionDeltaQ 0
  | k+1 => actionDeltaQ (k+1) - logLowerQ (certifiedActionQ k) / k.factorial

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


theorem certifiedAction_tail {j : ℕ} (hj : 9 ≤ j) : certifiedAction j = (j : ℝ)+1 := by
  unfold certifiedAction certifiedActionQ
  rw [List.getElem?_eq_none (by simpa using hj), Option.getD_none, Rat.cast_natCast]
  push_cast
  rfl

theorem certifiedAction_positive (j : ℕ) : 0 < certifiedAction j := by
  by_cases hj : j < 9
  · have h : ∀ i : Fin 9, 0 < certifiedActionQ i.val := by decide +kernel
    change 0 < (certifiedActionQ j : ℝ)
    exact_mod_cast h ⟨j,hj⟩
  · rw [certifiedAction_tail (by omega)]
    positivity

private theorem certifiedAction_le_add_one {j : ℕ} (hj : j < 9) :
    certifiedAction j ≤ j + 1 := by
  have h : ∀ i : Fin 9, certifiedActionQ i.val ≤ (i.val+1 : ℕ) := by decide +kernel
  change (certifiedActionQ j : ℝ) ≤ j+1
  exact_mod_cast h ⟨j,hj⟩

private theorem certifiedAction_log_ratio {j : ℕ} (hj : j < 9) :
    Real.log (((j : ℝ)+1)/certifiedAction j) ≤ 2 := by
  have h : ∀ i : Fin 9, ((rationalLogBounds ((i.val+1 : ℕ)/certifiedActionQ i.val)).2 : ℚ) ≤ 2 :=
    by decide +kernel
  have hq : (0 : ℚ) < (j+1 : ℕ)/certifiedActionQ j := by
    have hpos : (0 : ℚ) < certifiedActionQ j := by
      exact_mod_cast (show (0 : ℝ) < (certifiedActionQ j : ℝ) from certifiedAction_positive j)
    positivity
  have hb := (rationalLogBounds_correct _ hq).2
  have htwo : ((rationalLogBounds ((j+1 : ℕ)/certifiedActionQ j)).2 : ℝ) ≤ 2 := by
    exact_mod_cast h ⟨j,hj⟩
  simpa [certifiedAction] using hb.trans htwo

private noncomputable def deltaPoly (x : ℝ) : ℝ :=
  ∑ j ∈ range 42, (actionDeltaQ j : ℝ) * x^j

private noncomputable def logPoly (x : ℝ) : ℝ :=
  ∑ j ∈ range 41, ((logLowerQ (certifiedActionQ j) : ℚ) : ℝ) / j.factorial * x^j

private theorem scalarCorrectionUpper_eq (x : ℝ) :
    scalarCorrectionUpper x = deltaPoly x - x * logPoly x := by
  unfold scalarCorrectionUpper deltaPoly logPoly
  rw [sum_range_succ', sum_range_succ' (f := fun j => (actionDeltaQ j : ℝ) * x^j),
    mul_sum]
  have h : (∑ j ∈ range 41, upperCoeff (j+1) * x^(j+1)) =
      (∑ j ∈ range 41, (actionDeltaQ (j+1) : ℝ) * x^(j+1)) -
        (∑ j ∈ range 41, x * ((logLowerQ (certifiedActionQ j) : ℝ) / j.factorial * x^j)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [upperCoeff, upperCoeffQ, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, pow_succ]
    ring
  rw [h]
  simp only [upperCoeff, upperCoeffQ, pow_zero]
  ring

private noncomputable def truncLog (j : ℕ) : ℝ :=
  if j < 41 then (logLowerQ (certifiedActionQ j) : ℝ) else 0

private theorem truncLog_le_log (j : ℕ) : truncLog j ≤ Real.log (certifiedAction j) := by
  unfold truncLog
  split_ifs with hj
  · have h : (0 : ℚ) < certifiedActionQ j := by exact_mod_cast (show (0 : ℝ) < (certifiedActionQ j : ℝ) from certifiedAction_positive j)
    exact (rationalLogBounds_correct _ h).1
  · rw [certifiedAction_tail (by omega)]
    exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])

private theorem deltaCoeff (j : ℕ) :
    (actionDeltaQ j : ℝ) * (j.factorial : ℝ) = certifiedAction j - ((j : ℝ)+1) := by
  by_cases hj : j < 9
  · simp [actionDeltaQ, hj, certifiedAction,
      show (j.factorial : ℝ) ≠ 0 by positivity]
  · simp [actionDeltaQ, hj, certifiedAction_tail (by omega : 9 ≤ j)]

private theorem scalarRisk_le_correction {x : ℝ} (hx : 0 ≤ x) :
    poissonScalarRisk certifiedAction x ≤
      1 + x * Real.log x + Real.exp (-x) * scalarCorrectionUpper x := by
  let mass := poissonCountMass x
  let base := fun j => mass j * (x * Real.log x + ((j : ℝ) + 1) - x)
  let delta := fun j => (actionDeltaQ j : ℝ) * x^j
  let logs := fun j => truncLog j / j.factorial * x^j
  have hbase : HasSum base (1+x*Real.log x) := by
    have h₀ := (poissonCountMass_hasSum hx).mul_right (1+x*Real.log x-x)
    have h₁ := poissonCountMass_hasSum_mean hx
    convert h₀.add h₁ using 1
    · funext j
      dsimp [base,mass]
      ring
    · ring
  have hdelta : HasSum delta (deltaPoly x) := by
    refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
    have hj' : ¬ j < 9 := by simp only [mem_range, not_lt] at hj; omega
    simp [delta, actionDeltaQ, hj']
  have hlogs : HasSum logs (logPoly x) := by
    have h : HasSum logs (∑ j ∈ range 41, logs j) :=
      hasSum_sum_of_ne_finset_zero fun j hj => by
        simp [logs, truncLog, show ¬ j < 41 by simpa only [mem_range] using hj]
    convert h using 1
    exact sum_congr rfl fun j hj => by simp [logs, truncLog, mem_range.mp hj]
  have hsum := hbase.add ((hdelta.sub (hlogs.mul_left x)).mul_left (Real.exp (-x)))
  have hpoint (j : ℕ) : mass j * scalarLoss x (certifiedAction j) ≤
      base j + Real.exp (-x) * (delta j - x * logs j) := by
    have hlog : x * Real.log (x/certifiedAction j) =
        x * Real.log x - x * Real.log (certifiedAction j) := by
      rcases hx.eq_or_lt with hzero | hpos
      · simp [← hzero]
      · rw [Real.log_div hpos.ne' (certifiedAction_positive j).ne']
        ring
    have hD : certifiedAction j - ((j : ℝ)+1) =
        (actionDeltaQ j : ℝ) * j.factorial := (deltaCoeff j).symm
    have hF : (j.factorial : ℝ) ≠ 0 := by positivity
    have hineq := mul_le_mul_of_nonneg_left (truncLog_le_log j) hx
    have hm : 0 ≤ mass j := poissonCountMass_nonneg hx j
    calc
      _ ≤ mass j * (x * Real.log x - x * truncLog j + certifiedAction j - x) := by
        rw [scalarLoss, hlog]
        exact mul_le_mul_of_nonneg_left (by linarith) hm
      _ = _ := by
        dsimp only [base, delta, logs, mass]
        rw [poissonCountMass]
        have hD' : certifiedAction j = (actionDeltaQ j : ℝ) * j.factorial + j + 1 := by linarith
        rw [hD']
        field_simp
        ring
  have hmajor := (poissonScalarRisk_summable certifiedAction_positive
    (fun _ h => certifiedAction_tail h) hx).tsum_le_tsum hpoint hsum.summable
  unfold poissonScalarRisk
  rw [hsum.tsum_eq] at hmajor
  rw [scalarCorrectionUpper_eq]
  exact hmajor

private theorem cutoff_numeric :
    1 + 2 * 16 * ∑ j ∈ range 9, poissonCountMass 16 j ≤ (0.173 : ℝ) + 0.205*16 := by
  have hExp : (3000000 : ℝ) ≤ Real.exp 16 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 16) 15)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hsum : (∑ j ∈ range 9, (16 : ℝ)^j / (j.factorial : ℝ)) ≤ 200000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hinv : Real.exp (-16) ≤ 1 / (3000000 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hExp
  have hprod : (∑ j ∈ range 9, poissonCountMass 16 j) ≤ (200000 / 3000000 : ℝ) := by
    simp_rw [poissonCountMass, mul_div_assoc]
    rw [← mul_sum, div_eq_mul_inv, mul_comm (200000 : ℝ)]
    exact mul_le_mul (by simpa only [one_div] using hinv) hsum (by positivity) (by positivity)
  linarith

/-- Exact kernel-checked affine majorant of the scalar Poisson risk. -/
theorem certifiedAction_poisson_upper {x : ℝ} (hx : 0 ≤ x) :
    poissonScalarRisk certifiedAction x ≤ 0.173 + 0.205*x := by
  by_cases hb : x ≤ 16
  · have h := mul_le_mul_of_nonneg_left (scalarCorrectionUpper_envelope hx hb)
      (Real.exp_nonneg (-x))
    have he : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hs : Real.exp (-x) * ((0.173 + 0.205*x - 1 - x * Real.log x) * Real.exp x) =
        0.173 + 0.205*x - 1 - x * Real.log x := by
      rw [mul_left_comm, he, mul_one]
    rw [hs] at h
    have hr := scalarRisk_le_correction hx
    linarith
  · have hr := poissonScalarRisk_le_from_cutoff certifiedAction_positive
      (fun _ h => certifiedAction_tail h) (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)<16)
      (by norm_num : (9:ℝ) ≤ 16) (le_of_not_ge hb) (fun _ hj => certifiedAction_le_add_one hj)
      (fun _ hj => certifiedAction_log_ratio hj)
    exact hr.trans (cutoff_numeric.trans (by linarith [le_of_not_ge hb]))

end InfoTheory.Solutions.MinimaxKlLargeAlphabet
