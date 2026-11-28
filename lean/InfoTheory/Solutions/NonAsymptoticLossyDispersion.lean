import InfoTheory.Problems.NonAsymptoticLossyDispersion
import InfoTheory.Known.Certificates.NonAsymptoticLossyDispersion
import InfoTheory.Bridge.Gaussian
import InfoTheory.Bridge.MrsGerber
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Known.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Disproof of the Second-Order Dispersion Conjecture for Wyner–Ziv Coding

We disprove `InfoTheory.Problems.NonAsymptoticLossyDispersion.Statement` by exhibiting an
explicit finite-alphabet Wyner–Ziv source `(srcP, srcD)` on `Fin 4 × Fin 3` with
reconstruction alphabet `Fin 3` and strictly interior distortion threshold `D0`, together
with a constant `c > 0` such that for all sufficiently large blocklengths `n`,
`wynerZivFiniteRate srcP srcD n D0 (1 / 2) ≤ wynerZivRate srcP srcD D0 - c / √n`.
Since `stdNormalQuantile (1 - 1 / 2) = 0`, `Statement` requires
`√n · (R_WZ(n, D0, 1/2) - R_WZ(D0)) → 0`, a contradiction.
-/

open scoped BigOperators Topology NNReal
open MeasureTheory ProbabilityTheory Set Filter
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.NonAsymptoticLossyDispersion

namespace InfoTheory.Solutions.NonAsymptoticLossyDispersion

/-! ### Section 1: `stdNormalQuantile (1 - 1 / 2) = 0` -/

section StdNormalQuantileHalf

private lemma integrable_gaussianPdf1D_one : Integrable (gaussianPdf1D 1) volume := by
  have heq : gaussianPdf1D 1 = gaussianPDFReal 0 (1 : ℝ≥0) :=
    funext (gaussianPdf1D_eq_gaussianPDFReal zero_le_one)
  rw [heq]
  exact integrable_gaussianPDFReal 0 (1 : ℝ≥0)

private lemma integral_gaussianPdf1D_one : ∫ x : ℝ, gaussianPdf1D 1 x = 1 := by
  have heq : gaussianPdf1D 1 = gaussianPDFReal 0 (1 : ℝ≥0) :=
    funext (gaussianPdf1D_eq_gaussianPDFReal zero_le_one)
  rw [heq]
  exact integral_gaussianPDFReal_eq_one 0 one_ne_zero

private lemma gaussianPdf1D_one_even (x : ℝ) : gaussianPdf1D 1 (-x) = gaussianPdf1D 1 x := by
  unfold gaussianPdf1D
  simp

private lemma stdNormalCDF_eq_setIntegral (t : ℝ) :
    stdNormalCDF t = ∫ x in Iic t, gaussianPdf1D 1 x := by
  unfold stdNormalCDF
  rw [← integral_indicator measurableSet_Iic]
  rfl

private lemma stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  rw [stdNormalCDF_eq_setIntegral]
  have hint := integrable_gaussianPdf1D_one
  have hsplit : (∫ x in Iic (0 : ℝ), gaussianPdf1D 1 x) +
      (∫ x in Ioi (0 : ℝ), gaussianPdf1D 1 x) = ∫ x : ℝ, gaussianPdf1D 1 x := by
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) := Set.disjoint_left.mpr fun x h1 h2 =>
      not_lt.mpr (show x ≤ 0 from h1) (show 0 < x from h2)
    have hunion : Iic (0 : ℝ) ∪ Ioi (0 : ℝ) = Set.univ := Iic_union_Ioi
    rw [← setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn,
      hunion, setIntegral_univ]
  have hsymm : ∫ x in Ioi (0 : ℝ), gaussianPdf1D 1 x = ∫ x in Iic (0 : ℝ), gaussianPdf1D 1 x := by
    have hneg := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := gaussianPdf1D 1)
    simp only [neg_zero] at hneg
    rw [← hneg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    exact (gaussianPdf1D_one_even x).symm
  rw [hsymm, integral_gaussianPdf1D_one] at hsplit
  linarith

private lemma stdNormalCDF_lt_half_of_neg {t : ℝ} (ht : t < 0) : stdNormalCDF t < 1 / 2 := by
  rw [← stdNormalCDF_zero, stdNormalCDF_eq_setIntegral, stdNormalCDF_eq_setIntegral]
  have hint := integrable_gaussianPdf1D_one
  have hdisj : Disjoint (Iic t) (Ioc t 0) := Set.disjoint_left.mpr fun x h1 h2 =>
    not_lt.mpr (show x ≤ t from h1) (show t < x from h2.1)
  have hunion : Iic t ∪ Ioc t 0 = Iic (0 : ℝ) := Iic_union_Ioc_eq_Iic ht.le
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
  suffices hpos : 0 < ∫ x in Ioc t 0, gaussianPdf1D 1 x by linarith
  have hle : ∀ x ∈ Ioc t 0, gaussianPdf1D 1 t ≤ gaussianPdf1D 1 x := by
    intro x hx
    unfold gaussianPdf1D
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply Real.exp_le_exp.mpr
    have hsq : x ^ 2 ≤ t ^ 2 := by nlinarith [hx.1, hx.2]
    linarith
  have hconst_int : IntegrableOn (fun _ : ℝ => gaussianPdf1D 1 t) (Ioc t 0) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have hmono : (∫ _ in Ioc t 0, gaussianPdf1D 1 t) ≤ ∫ x in Ioc t 0, gaussianPdf1D 1 x :=
    setIntegral_mono_on hconst_int hint.integrableOn measurableSet_Ioc hle
  have hval : ∫ _ in Ioc t 0, gaussianPdf1D 1 t = (-t) * gaussianPdf1D 1 t := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hgt : 0 < (-t) * gaussianPdf1D 1 t :=
    mul_pos (by linarith) (gaussianPdf1D_pos zero_lt_one t)
  linarith

private lemma stdNormalQuantile_half : stdNormalQuantile (1 - (1 : ℝ) / 2) = 0 := by
  have hhalf : (1 : ℝ) - (1 : ℝ) / 2 = 1 / 2 := by norm_num
  rw [hhalf]
  unfold stdNormalQuantile
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · show (1 : ℝ) / 2 ≤ stdNormalCDF 0
    rw [stdNormalCDF_zero]
  · intro t ht
    by_contra hlt
    push Not at hlt
    exact not_lt.mpr ht (stdNormalCDF_lt_half_of_neg hlt)

end StdNormalQuantileHalf

/-! ### Section 2: Elementary Helpers & Point-to-Point Golden-Ratio Segment (Claim 1) -/

section HelpersAndClaim1

private lemma log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two

private lemma log2_two : log2 2 = 1 := by
  unfold log2; exact div_self log_two_pos.ne'

private lemma log2_one : log2 1 = 0 := by
  unfold log2; simp

private lemma log2_inv {x : ℝ} : log2 x⁻¹ = -log2 x := by
  unfold log2; rw [Real.log_inv, neg_div]

private lemma log2_pow (x : ℝ) (k : ℕ) : log2 (x ^ k) = (k : ℝ) * log2 x := by
  unfold log2; rw [Real.log_pow, mul_div_assoc]

private lemma log2_two_rpow (r : ℝ) : log2 ((2 : ℝ) ^ r) = r := by
  unfold log2
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  field_simp [log_two_pos.ne']

private lemma two_rpow_log2 {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ log2 x = x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold log2
  have : Real.log 2 * (Real.log x / Real.log 2) = Real.log x := by field_simp [log_two_pos.ne']
  rw [this, Real.exp_log hx]

private lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos.le

private lemma log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y := by
  unfold log2
  exact div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log_two_pos

private lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

private lemma negPLogP_mul_nonneg' {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    negPLogP (s * t) = s * negPLogP t + t * negPLogP s := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp [negPLogP]
  rcases ht.eq_or_lt with rfl | ht'
  · simp [negPLogP]
  have hst : 0 < s * t := mul_pos hs' ht'
  simp only [negPLogP, not_le.mpr hs', not_le.mpr ht', not_le.mpr hst, ↓reduceIte]
  rw [log2_mul_pos hs' ht']
  ring

/-- Golden ratio constants for the `S = 0` point-to-point linear segment. -/
private noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
private noncomputable def tGR : ℝ := (Real.sqrt 5 - 1) / 2
private noncomputable def lamStar : ℝ := log2 phi
private noncomputable def p0Minus : ℝ := tGR ^ 2 / 2
private noncomputable def d0Minus : ℝ := 3 * p0Minus
private noncomputable def r0Minus : ℝ := 1 - binaryEntropy p0Minus

private lemma sqrt5_gt : (22 / 10 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma sqrt5_lt : Real.sqrt 5 < (23 / 10 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma phi_pos : 0 < phi := by unfold phi; linarith [sqrt5_gt]
private lemma tGR_pos : 0 < tGR := by unfold tGR; linarith [sqrt5_gt]
private lemma tGR_lt_one : tGR < 1 := by unfold tGR; linarith [sqrt5_lt]

private lemma phi_mul_tGR : phi * tGR = 1 := by
  unfold phi tGR
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma tGR_sq : tGR ^ 2 = 1 - tGR := by
  unfold tGR
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma tGR_cube_avg : (1 + tGR ^ 3) / 2 = tGR := by
  have h := tGR_sq
  nlinarith

private lemma two_rpow_neg_lamStar : (2 : ℝ) ^ (-lamStar) = tGR := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), lamStar, two_rpow_log2 phi_pos]
  have h := phi_mul_tGR
  field_simp [phi_pos.ne']
  linarith

private lemma lamStar_gt_half : (1 / 2 : ℝ) < lamStar := by
  unfold lamStar
  have h : (2 : ℝ) < phi ^ 2 := by unfold phi; nlinarith [sqrt5_gt]
  have h2 : log2 2 < log2 (phi ^ 2) := log2_lt_log2 (by norm_num) h
  rw [log2_two, log2_pow] at h2
  push_cast at h2
  linarith

private lemma lamStar_lt_one : lamStar < 1 := by
  unfold lamStar
  have h : phi < 2 := by unfold phi; linarith [sqrt5_lt]
  have h2 := log2_lt_log2 phi_pos h
  rwa [log2_two] at h2

private lemma p0Minus_pos : 0 < p0Minus := by
  unfold p0Minus; exact div_pos (sq_pos_of_pos tGR_pos) (by norm_num)

private lemma p0Minus_lt_half : p0Minus < 1 / 2 := by
  unfold p0Minus
  have : tGR ^ 2 < 1 := by nlinarith [tGR_pos, tGR_lt_one]
  linarith

private lemma d0Minus_lt_three_fifths : d0Minus < 3 / 5 := by
  unfold d0Minus p0Minus
  rw [tGR_sq]
  unfold tGR
  linarith [sqrt5_gt]

private lemma one_sub_p0Minus_eq : 1 - p0Minus = 1 / (2 * tGR) := by
  have hsq := tGR_sq
  unfold p0Minus
  field_simp [tGR_pos.ne']
  nlinarith

private lemma r0Minus_eq : r0Minus = lamStar * (1 - d0Minus) := by
  unfold r0Minus binaryEntropy negPLogP
  have hp : 0 < p0Minus := p0Minus_pos
  have h1mp : 0 < 1 - p0Minus := by linarith [p0Minus_lt_half]
  rw [ite_eq_right (not_le.mpr hp), ite_eq_right (not_le.mpr h1mp)]
  have hlogt : log2 tGR = -lamStar := by
    have : tGR = phi⁻¹ := by
      have h := phi_mul_tGR; field_simp [phi_pos.ne']; linarith
    rw [this, log2_inv]; rfl
  have hlog_p : log2 p0Minus = 2 * log2 tGR - 1 := by
    unfold p0Minus
    rw [log2_div_pos (sq_pos_of_pos tGR_pos) (by norm_num), log2_pow, log2_two]
    push_cast; ring
  have h2t : 0 < 2 * tGR := mul_pos (by norm_num) tGR_pos
  have hlog_1mp : log2 (1 - p0Minus) = -1 - log2 tGR := by
    rw [one_sub_p0Minus_eq, log2_div_pos zero_lt_one h2t, log2_one,
      log2_mul_pos (by norm_num) tGR_pos, log2_two]
    ring
  rw [hlog_p, hlog_1mp, hlogt]
  unfold d0Minus
  ring

/-- Unscaled distortion `d₀` on `Bool × Fin 3` (`0 ↔ false`, `1 ↔ true`, `2 ↔ e`). -/
private def d0Unscaled (b : Bool) (xh : Fin 3) : ℝ :=
  match b, xh.val with
  | false, 0 => 0
  | false, 1 => 3
  | true, 0 => 3
  | true, 1 => 0
  | _, _ => 1

private lemma d0Unscaled_nonneg (b : Bool) (xh : Fin 3) : 0 ≤ d0Unscaled b xh := by
  cases b <;> fin_cases xh <;> norm_num [d0Unscaled]

private lemma two_rpow_neg_lamStar_d0 (b : Bool) (xh : Fin 3) :
    (2 : ℝ) ^ (-(lamStar * d0Unscaled b xh)) =
      match b, xh.val with
      | false, 0 => 1
      | false, 1 => tGR ^ 3
      | true, 0 => tGR ^ 3
      | true, 1 => 1
      | _, _ => tGR := by
  cases b <;> fin_cases xh <;> simp only [d0Unscaled]
  · simp
  · rw [show -(lamStar * 3) = (-lamStar) * (3 : ℕ) by push_cast; ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), two_rpow_neg_lamStar, Real.rpow_natCast]
  · rw [mul_one, two_rpow_neg_lamStar]
  · rw [show -(lamStar * 3) = (-lamStar) * (3 : ℕ) by push_cast; ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), two_rpow_neg_lamStar, Real.rpow_natCast]
  · simp
  · rw [mul_one, two_rpow_neg_lamStar]

/-- **Claim 1 (Lower Bound):** For every joint distribution `Q` on `Bool × Fin 3` with
    uniform `Bool`-marginal, `I(B; Xhat) ≥ lamStar * (1 - E[d₀(B, Xhat)])`. -/
private theorem claim1_lower (Q : ProbDist (Bool × Fin 3))
    (hB : ∀ b : Bool, Q.fst.pmf b = 1 / 2) :
    lamStar * (1 - ∑ bx : Bool × Fin 3, Q.pmf bx * d0Unscaled bx.1 bx.2) ≤ mutualInfo Q := by
  let q : Fin 3 → ℝ := fun xh => Q.snd.pmf xh
  let Z : Bool → ℝ := fun b => ∑ xh : Fin 3, q xh * (2 : ℝ) ^ (-(lamStar * d0Unscaled b xh))
  have hZ_avg : (Z false + Z true) / 2 = tGR := by
    have hq_sum : q 0 + q 1 + q 2 = 1 := by
      have := Q.snd.sum_one; rwa [Fin.sum_univ_three] at this
    have hZ0 : Z false = q 0 + q 1 * tGR ^ 3 + q 2 * tGR := by
      simp [Z, Fin.sum_univ_three, two_rpow_neg_lamStar_d0]
    have hZ1 : Z true = q 0 * tGR ^ 3 + q 1 + q 2 * tGR := by
      simp [Z, Fin.sum_univ_three, two_rpow_neg_lamStar_d0]
    rw [hZ0, hZ1]
    have hcube : 1 + tGR ^ 3 = 2 * tGR := by linarith [tGR_cube_avg]
    calc (q 0 + q 1 * tGR ^ 3 + q 2 * tGR + (q 0 * tGR ^ 3 + q 1 + q 2 * tGR)) / 2
        = ((q 0 + q 1) * (1 + tGR ^ 3) + 2 * q 2 * tGR) / 2 := by ring
      _ = ((q 0 + q 1) * (2 * tGR) + 2 * q 2 * tGR) / 2 := by rw [hcube]
      _ = (q 0 + q 1 + q 2) * tGR := by ring
      _ = tGR := by rw [hq_sum, one_mul]
  have hZ_pos : ∀ b : Bool, 0 < Z b := by
    intro b
    have hq_sum : ∑ xh : Fin 3, q xh = 1 := Q.snd.sum_one
    have hex : ∃ xh : Fin 3, 0 < q xh := by
      by_contra h; push Not at h
      have h0 : ∑ xh : Fin 3, q xh = 0 :=
        Finset.sum_eq_zero fun xh _ => le_antisymm (h xh) (Q.snd.nonneg xh)
      linarith
    obtain ⟨xh₀, hxh₀⟩ := hex
    refine lt_of_lt_of_le (mul_pos hxh₀
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(lamStar * d0Unscaled b xh₀)))) ?_
    exact Finset.single_le_sum (f := fun xh => q xh * (2 : ℝ) ^ (-(lamStar * d0Unscaled b xh)))
      (fun xh _ => mul_nonneg (Q.snd.nonneg xh) (Real.rpow_nonneg (by norm_num) _))
      (Finset.mem_univ xh₀)
  -- Concavity of log: `(log2 (Z false) + log2 (Z true)) / 2 ≤ log2 tGR = -lamStar`.
  have hlogZ : (1 / 2 : ℝ) * log2 (Z false) + (1 / 2 : ℝ) * log2 (Z true) ≤ -lamStar := by
    have hgm : Z false * Z true ≤ tGR ^ 2 := by
      have hsum : Z false + Z true = 2 * tGR := by linarith [hZ_avg]
      have h4 : 4 * (Z false * Z true) ≤ (Z false + Z true) ^ 2 := by
        nlinarith [sq_nonneg (Z false - Z true)]
      rw [hsum] at h4
      nlinarith
    have hlog := log2_le_log2 (mul_pos (hZ_pos false) (hZ_pos true)) hgm
    rw [log2_mul_pos (hZ_pos false) (hZ_pos true), log2_pow] at hlog
    have hlogt : log2 tGR = -lamStar := by
      have : tGR = phi⁻¹ := by have h := phi_mul_tGR; field_simp [phi_pos.ne']; linarith
      rw [this, log2_inv]; rfl
    rw [hlogt] at hlog
    push_cast at hlog
    linarith
  -- Tilted distribution `Ptilde(b, xh) = (1/2) * q(xh) * 2^(-lamStar * d0(b, xh)) / Z b`.
  let Ptilde : ProbDist (Bool × Fin 3) :=
    { pmf := fun bx => (1 / 2 : ℝ) * q bx.2 * (2 : ℝ) ^ (-(lamStar * d0Unscaled bx.1 bx.2)) / Z bx.1
      nonneg := fun bx => div_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (Q.snd.nonneg bx.2))
          (Real.rpow_nonneg (by norm_num) _)) (hZ_pos bx.1).le
      sum_one := by
        rw [Fintype.sum_prod_type]
        have heach : ∀ b : Bool,
            ∑ xh : Fin 3, (1 / 2 : ℝ) * q xh * (2 : ℝ) ^ (-(lamStar * d0Unscaled b xh)) / Z b =
              1 / 2 := by
          intro b
          rw [← Finset.sum_div]
          have hfact : ∑ xh : Fin 3, (1 / 2 : ℝ) * q xh * (2 : ℝ) ^ (-(lamStar * d0Unscaled b xh)) =
              (1 / 2 : ℝ) * Z b := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun xh _ => by ring
          rw [hfact]
          field_simp [(hZ_pos b).ne']
        rw [Fintype.sum_bool, heach true, heach false]
        norm_num }
  have hpt_pos_of_q : ∀ bx : Bool × Fin 3, 0 < Q.pmf bx → 0 < Ptilde.pmf bx := by
    intro bx hpos
    have hq_pos : 0 < q bx.2 := lt_of_lt_of_le hpos (InfoTheory.Known.pmf_le_snd Q bx.1 bx.2)
    exact div_pos (mul_pos (mul_pos (by norm_num) hq_pos)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)) (hZ_pos bx.1)
  have hac : AbsCont Q Ptilde := by
    intro bx hpt0
    by_contra hne
    have hpos : 0 < Q.pmf bx := lt_of_le_of_ne (Q.nonneg bx) (Ne.symm hne)
    exact (hpt_pos_of_q bx hpos).ne' hpt0
  have hkl : 0 ≤ klDivergence Q Ptilde := klDivergence_nonneg Q Ptilde hac
  have hkl_eq : klDivergence Q Ptilde =
      mutualInfo Q + lamStar * (∑ bx : Bool × Fin 3, Q.pmf bx * d0Unscaled bx.1 bx.2) +
      ((1 / 2 : ℝ) * log2 (Z false) + (1 / 2 : ℝ) * log2 (Z true)) := by
    have hmi : mutualInfo Q = klDivergence Q (Q.fst.prod Q.snd) := by
      have h1 := InfoTheory.Known.mutualInfo_mul_log_two Q
      have h2 : klDivergence Q (Q.fst.prod Q.snd) * Real.log 2 =
          ∑ ab : Bool × Fin 3,
            if Q.pmf ab ≤ 0 then 0 else Q.pmf ab * Real.log (Q.pmf ab / (Q.fst.pmf ab.1 * Q.snd.pmf ab.2)) := by
        unfold klDivergence log2
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ab _ => ?_
        change (if Q.pmf ab ≤ 0 then 0 else Q.pmf ab * (Real.log (Q.pmf ab / (Q.fst.pmf ab.1 * Q.snd.pmf ab.2)) / Real.log 2)) * Real.log 2 = _
        split_ifs
        · ring
        · field_simp [log_two_pos.ne']
      exact mul_right_cancel₀ log_two_pos.ne' (h1.trans h2.symm)
    rw [hmi]
    unfold klDivergence
    have hZ_sum : (1 / 2 : ℝ) * log2 (Z false) + (1 / 2 : ℝ) * log2 (Z true) =
        ∑ bx : Bool × Fin 3, Q.pmf bx * log2 (Z bx.1) := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.sum_mul]
      rw [Fintype.sum_bool]
      have hft : ∑ i : Fin 3, Q.pmf (true, i) = 1 / 2 := hB true
      have hff : ∑ i : Fin 3, Q.pmf (false, i) = 1 / 2 := hB false
      rw [hft, hff]; ring
    rw [hZ_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun bx _ => ?_
    by_cases h0 : Q.pmf bx ≤ 0
    · have hzero : Q.pmf bx = 0 := le_antisymm h0 (Q.nonneg bx)
      simp [hzero]
    · have hpos : 0 < Q.pmf bx := lt_of_not_ge h0
      have hq_pos : 0 < q bx.2 := lt_of_lt_of_le hpos (InfoTheory.Known.pmf_le_snd Q bx.1 bx.2)
      have hpow_pos : 0 < (2 : ℝ) ^ (-(lamStar * d0Unscaled bx.1 bx.2)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hpt_pos : 0 < Ptilde.pmf bx := hpt_pos_of_q bx hpos
      have hps_pos : 0 < (Q.fst.prod Q.snd).pmf bx := by
        change 0 < Q.fst.pmf bx.1 * Q.snd.pmf bx.2
        rw [hB bx.1]; exact mul_pos (by norm_num) hq_pos
      rw [ite_eq_right h0, ite_eq_right h0]
      have hlog_ratio : log2 (Q.pmf bx / Ptilde.pmf bx) =
          log2 (Q.pmf bx / (Q.fst.prod Q.snd).pmf bx) + lamStar * d0Unscaled bx.1 bx.2 + log2 (Z bx.1) := by
        rw [log2_div_pos hpos hpt_pos, log2_div_pos hpos hps_pos]
        have hps_eq : (Q.fst.prod Q.snd).pmf bx = (1 / 2 : ℝ) * q bx.2 := by
          change Q.fst.pmf bx.1 * Q.snd.pmf bx.2 = _; rw [hB bx.1]
        have hpt_eq : Ptilde.pmf bx = ((1 / 2 : ℝ) * q bx.2) * (2 : ℝ) ^ (-(lamStar * d0Unscaled bx.1 bx.2)) / Z bx.1 := rfl
        rw [hps_eq, hpt_eq,
          log2_div_pos (mul_pos (mul_pos (by norm_num) hq_pos) hpow_pos) (hZ_pos bx.1),
          log2_mul_pos (mul_pos (by norm_num) hq_pos) hpow_pos,
          log2_two_rpow]
        ring
      rw [hlog_ratio]; ring
  linarith

end HelpersAndClaim1

/-! ### Section 3: Binary Symmetric Wyner–Ziv Supporting Hyperplane (Claim 2) -/

section Claim2

/-- Crossover parameter `γ = 10⁻⁵`, `p₀ = (1 - γ) / 2 = 99999 / 200000`. -/
private noncomputable def gam : ℝ := 1 / 100000
private noncomputable def p0 : ℝ := (1 - gam) / 2

private lemma gam_pos : 0 < gam := by unfold gam; norm_num
private lemma gam_lt_one : gam < 1 := by unfold gam; norm_num
private lemma p0_gt_quarter : (1 / 4 : ℝ) < p0 := by unfold p0 gam; norm_num
private lemma p0_lt_half : p0 < 1 / 2 := by unfold p0 gam; norm_num
private lemma p0_pos : 0 < p0 := by linarith [p0_gt_quarter]
private lemma one_sub_two_p0 : 1 - 2 * p0 = gam := by unfold p0; ring

private lemma binaryConv_p0_eq (α : ℝ) : binaryConv p0 α = p0 + gam * α := by
  unfold binaryConv; rw [← one_sub_two_p0]; ring

private lemma one_sub_two_binaryConv_p0 (α : ℝ) :
    1 - 2 * binaryConv p0 α = gam * (1 - 2 * α) := by
  rw [binaryConv_p0_eq, ← one_sub_two_p0]; ring

/-- Derivative of `binaryEntropy` on `(0, 1)`: `h₂'(x) = log₂((1 - x) / x)`. -/
private noncomputable def h2Deriv (x : ℝ) : ℝ :=
  (Real.log (1 - x) - Real.log x) / Real.log 2

private noncomputable def gFun (α : ℝ) : ℝ :=
  binaryEntropy (binaryConv p0 α) - binaryEntropy α

private noncomputable def gDeriv (α : ℝ) : ℝ :=
  gam * h2Deriv (binaryConv p0 α) - h2Deriv α

private lemma hasDerivAt_binaryEntropy' {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binaryEntropy (h2Deriv x) x := by
  have hbin : HasDerivAt Real.binEntropy (Real.log (1 - x) - Real.log x) x := by
    have hd := (Real.differentiableAt_binEntropy hx0.ne' hx1.ne).hasDerivAt
    rwa [Real.deriv_binEntropy] at hd
  have hdiv := hbin.div_const (Real.log 2)
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
  exact InfoTheory.Known.binaryEntropy_eq_binEntropy ht.1.le ht.2.le

private lemma hasDerivAt_h2Deriv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt h2Deriv (-(1 / (x * (1 - x) * Real.log 2))) x := by
  have h1 : 1 - x ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - x)) x := by
    simpa using ((hasDerivAt_id x).const_sub (1 : ℝ)).log h1
  have hd2 : HasDerivAt (fun t : ℝ => Real.log t) (1 / x) x := by
    simpa using (hasDerivAt_id x).log hx0.ne'
  have hsub := (hd1.sub hd2).div_const (Real.log 2)
  have heq : ((-1) / (1 - x) - 1 / x) / Real.log 2 = -(1 / (x * (1 - x) * Real.log 2)) := by
    field_simp [hx0.ne', h1, log_two_pos.ne']
    ring
  rw [← heq]
  exact hsub

private lemma h2Deriv_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) : 0 < h2Deriv x := by
  unfold h2Deriv
  exact div_pos (sub_pos.mpr (Real.log_lt_log hx0 (by linarith))) log_two_pos

private lemma h2Deriv_strictAntiOn : StrictAntiOn h2Deriv (Ioo 0 1) := by
  have hcont : ContinuousOn h2Deriv (Ioo 0 1) := fun x hx =>
    (hasDerivAt_h2Deriv hx.1 hx.2).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_h2Deriv hx.1 hx.2).deriv]
  have hden : 0 < x * (1 - x) * Real.log 2 :=
    mul_pos (mul_pos hx.1 (by linarith [hx.2])) log_two_pos
  exact neg_lt_zero.mpr (div_pos one_pos hden)

private lemma hasDerivAt_gFun {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    HasDerivAt gFun (gDeriv α) α := by
  have hlin : HasDerivAt (fun t => binaryConv p0 t) gam α := by
    have : (fun t => binaryConv p0 t) = (fun t => p0 + gam * t) := funext binaryConv_p0_eq
    rw [this]
    simpa using ((hasDerivAt_id α).const_mul gam).const_add p0
  have hc := binaryConv_mem_Icc_half p0_pos.le p0_lt_half.le hα0.le hα1.le
  have hc0 : 0 < binaryConv p0 α := by rw [binaryConv_p0_eq]; nlinarith [p0_pos, gam_pos]
  have hc1 : binaryConv p0 α < 1 := by linarith [hc.2]
  have h1 : HasDerivAt (fun t => binaryEntropy (binaryConv p0 t))
      (h2Deriv (binaryConv p0 α) * gam) α :=
    (hasDerivAt_binaryEntropy' hc0 hc1).comp α hlin
  have h2 := hasDerivAt_binaryEntropy' hα0 (by linarith)
  have heq : h2Deriv (binaryConv p0 α) * gam - h2Deriv α = gDeriv α := by unfold gDeriv; ring
  rw [← heq]
  exact h1.sub h2

private lemma gDeriv_strictMonoOn : StrictMonoOn gDeriv (Ioo 0 (1 / 2)) := by
  have hderiv : ∀ α ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt gDeriv
        ((1 / (α * (1 - α)) - gam ^ 2 / (binaryConv p0 α * (1 - binaryConv p0 α))) / Real.log 2) α := by
    intro α hα
    have hlin : HasDerivAt (fun t => binaryConv p0 t) gam α := by
      have : (fun t => binaryConv p0 t) = (fun t => p0 + gam * t) := funext binaryConv_p0_eq
      rw [this]
      simpa using ((hasDerivAt_id α).const_mul gam).const_add p0
    have hc0 : 0 < binaryConv p0 α := by rw [binaryConv_p0_eq]; nlinarith [p0_pos, gam_pos, hα.1]
    have hc1 : binaryConv p0 α < 1 / 2 := by
      have := one_sub_two_binaryConv_p0 α
      have : 0 < gam * (1 - 2 * α) := mul_pos gam_pos (by linarith [hα.2])
      linarith
    have h1 := ((hasDerivAt_h2Deriv hc0 (by linarith)).comp α hlin).const_mul gam
    have h2 := hasDerivAt_h2Deriv hα.1 (by linarith [hα.2])
    have hsub := h1.sub h2
    have hfun : ((fun y => gam * (h2Deriv ∘ binaryConv p0) y) - h2Deriv) = gDeriv := by
      funext y; simp [gDeriv]
    have hval : gam * (-(1 / (binaryConv p0 α * (1 - binaryConv p0 α) * Real.log 2)) * gam) -
        -(1 / (α * (1 - α) * Real.log 2)) =
        (1 / (α * (1 - α)) - gam ^ 2 / (binaryConv p0 α * (1 - binaryConv p0 α))) / Real.log 2 := by
      have hd1 : α * (1 - α) ≠ 0 := (mul_pos hα.1 (by linarith [hα.2])).ne'
      have hd2 : binaryConv p0 α * (1 - binaryConv p0 α) ≠ 0 := (mul_pos hc0 (by linarith)).ne'
      field_simp [hd1, hd2, log_two_pos.ne']
      ring
    rwa [hfun, hval] at hsub
  have hcont : ContinuousOn gDeriv (Ioo 0 (1 / 2)) := fun α hα =>
    (hderiv α hα).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (1 / 2)) hcont fun α hα => ?_
  rw [interior_Ioo] at hα
  rw [(hderiv α hα).deriv]
  refine div_pos ?_ log_two_pos
  set u := 1 - 2 * α
  have hu0 : 0 < u := by dsimp [u]; linarith [hα.2]
  have hu1 : u < 1 := by dsimp [u]; linarith [hα.1]
  have h4a : 4 * (α * (1 - α)) = 1 - u ^ 2 := by dsimp [u]; ring
  have h4c : 4 * (binaryConv p0 α * (1 - binaryConv p0 α)) = 1 - gam ^ 2 * u ^ 2 := by
    have h1 : 1 - 2 * binaryConv p0 α = gam * u := one_sub_two_binaryConv_p0 α
    have h2 : (1 - 2 * binaryConv p0 α) ^ 2 = (gam * u) ^ 2 := by rw [h1]
    linarith [show 4 * (binaryConv p0 α * (1 - binaryConv p0 α)) = 1 - (1 - 2 * binaryConv p0 α) ^ 2 by ring,
              show (gam * u) ^ 2 = gam ^ 2 * u ^ 2 by ring]
  have hd1 : 0 < α * (1 - α) := mul_pos hα.1 (by linarith [hα.2])
  have hd2 : 0 < binaryConv p0 α * (1 - binaryConv p0 α) := by
    have hgu : gam * u < 1 := by nlinarith [gam_pos, gam_lt_one, hu0, hu1]
    have hgu_pos : 0 < gam * u := mul_pos gam_pos hu0
    have hsq : (gam * u) ^ 2 < 1 := by nlinarith
    have hsq' : gam ^ 2 * u ^ 2 = (gam * u) ^ 2 := by ring
    linarith
  rw [sub_pos, div_lt_div_iff₀ hd2 hd1]
  have hdiff : 1 - gam ^ 2 * u ^ 2 - gam ^ 2 * (1 - u ^ 2) = 1 - gam ^ 2 := by ring
  have hpos : 0 < 1 - gam ^ 2 := by nlinarith [gam_pos, gam_lt_one]
  nlinarith

private lemma gFun_continuousOn : ContinuousOn gFun (Icc 0 (1 / 2)) := by
  have h1 : ContinuousOn (fun α => binaryEntropy (binaryConv p0 α)) (Icc 0 (1 / 2)) := by
    refine binaryEntropy_continuousOn.comp ?_ ?_
    · have : binaryConv p0 = (fun α => p0 + gam * α) := funext binaryConv_p0_eq
      rw [this]; fun_prop
    · intro α hα
      have hc := binaryConv_mem_Icc_half p0_pos.le p0_lt_half.le hα.1 hα.2
      exact ⟨hc.1, by linarith [hc.2]⟩
  have h2 : ContinuousOn binaryEntropy (Icc 0 (1 / 2)) :=
    binaryEntropy_continuousOn.mono (Icc_subset_Icc_right (by norm_num))
  exact h1.sub h2

private lemma gFun_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) : 0 < gFun α := by
  unfold gFun
  have hc := binaryConv_mem_Icc_half p0_pos.le p0_lt_half.le hα0 hα1.le
  have hlt : α < binaryConv p0 α := by
    rw [binaryConv_p0_eq, ← one_sub_two_p0]; nlinarith [p0_pos]
  exact sub_pos.mpr (binaryEntropy_strictMonoOn ⟨hα0, hα1.le⟩ hc hlt)

/-- Existence of the unique tangent point `dc ∈ (0, p₀)` with `g'(dc) = -g(dc) / (p₀ - dc)`. -/
private lemma exists_dc :
    ∃ d ∈ Ioo (0 : ℝ) p0, gFun d + gDeriv d * (p0 - d) = 0 := by
  let psi : ℝ → ℝ := fun α => gFun α + gDeriv α * (p0 - α)
  -- Pick a small explicit `α₀ ∈ (0, p₀ / 2]` where `psi α₀ < 0`.
  let M : ℝ := gam * h2Deriv p0 + 10 / p0 + 2
  have hM_pos : 0 < M := by
    have h1 := h2Deriv_pos p0_pos p0_lt_half
    have h2 : 0 < 10 / p0 := div_pos (by norm_num) p0_pos
    dsimp [M]; nlinarith [gam_pos]
  let α₀ : ℝ := min (p0 / 2) (Real.exp (-(M * Real.log 2)))
  have hα0_pos : 0 < α₀ := lt_min (by linarith [p0_pos]) (Real.exp_pos _)
  have hα0_le_half : α₀ ≤ p0 / 2 := min_le_left _ _
  have hα0_lt_p0 : α₀ < p0 := by linarith [p0_pos]
  have hα0_le_exp : α₀ ≤ Real.exp (-(M * Real.log 2)) := min_le_right _ _
  have hpsi_neg : psi α₀ < 0 := by
    have hconv_gt : p0 < binaryConv p0 α₀ := by
      rw [binaryConv_p0_eq]; nlinarith [gam_pos]
    have hconv_lt1 : binaryConv p0 α₀ < 1 := by
      have hc := binaryConv_mem_Icc_half p0_pos.le p0_lt_half.le hα0_pos.le (by linarith [p0_lt_half])
      linarith [hc.2]
    have hh2_conv : h2Deriv (binaryConv p0 α₀) < h2Deriv p0 :=
      h2Deriv_strictAntiOn ⟨p0_pos, by linarith [p0_lt_half]⟩ ⟨by linarith [p0_pos], hconv_lt1⟩ hconv_gt
    have hlog_α0 : Real.log α₀ ≤ -(M * Real.log 2) := by
      have h := Real.log_le_log hα0_pos hα0_le_exp
      rwa [Real.log_exp] at h
    have h1m_ge : (1 / 2 : ℝ) ≤ 1 - α₀ := by linarith [p0_lt_half]
    have hlog_1m : -Real.log 2 ≤ Real.log (1 - α₀) := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) h1m_ge
      rwa [one_div, Real.log_inv] at h
    have hh2_α0 : M - 1 ≤ h2Deriv α₀ := by
      unfold h2Deriv
      rw [le_div_iff₀ log_two_pos]
      linarith
    have hgD : gDeriv α₀ < -(10 / p0) := by
      unfold gDeriv
      have : gam * h2Deriv (binaryConv p0 α₀) < gam * h2Deriv p0 :=
        mul_lt_mul_of_pos_left hh2_conv gam_pos
      dsimp [M] at hh2_α0
      linarith
    have hg_le1 : gFun α₀ ≤ 1 := by
      unfold gFun
      have hc := binaryConv_mem_Icc_half p0_pos.le p0_lt_half.le hα0_pos.le (by linarith [p0_lt_half])
      have h1 := InfoTheory.Known.binaryEntropy_le_one hc.1 (by linarith [hc.2])
      have h2 := InfoTheory.Known.binaryEntropy_nonneg hα0_pos.le (by linarith [p0_lt_half])
      linarith
    have hpma : p0 / 2 ≤ p0 - α₀ := by linarith
    have hprod : gDeriv α₀ * (p0 - α₀) < -(10 / p0) * (p0 / 2) := by
      calc gDeriv α₀ * (p0 - α₀)
          < -(10 / p0) * (p0 - α₀) := mul_lt_mul_of_pos_right hgD (by linarith)
        _ ≤ -(10 / p0) * (p0 / 2) := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 10) p0_pos]
    have hsimp : -(10 / p0) * (p0 / 2) = -5 := by field_simp [p0_pos.ne']; ring
    dsimp [psi]
    linarith
  have hpsi_pos : 0 < psi p0 := by
    dsimp [psi]; simp only [sub_self, mul_zero, add_zero]
    exact gFun_pos p0_pos.le p0_lt_half
  have hcont_psi : ContinuousOn psi (Icc α₀ p0) := by
    have hsub : ∀ x ∈ Icc α₀ p0, x ∈ Ioo (0 : ℝ) (1 / 2) := fun x hx =>
      ⟨lt_of_lt_of_le hα0_pos hx.1, lt_of_le_of_lt hx.2 p0_lt_half⟩
    have hcg : ContinuousOn gFun (Icc α₀ p0) :=
      gFun_continuousOn.mono fun x hx => ⟨(hsub x hx).1.le, (hsub x hx).2.le⟩
    have hcgd : ContinuousOn gDeriv (Icc α₀ p0) := by
      intro x hx
      have hxm := hsub x hx
      have hlin : HasDerivAt (fun t => binaryConv p0 t) gam x := by
        have : (fun t => binaryConv p0 t) = (fun t => p0 + gam * t) := funext binaryConv_p0_eq
        rw [this]; simpa using ((hasDerivAt_id x).const_mul gam).const_add p0
      have hc0 : 0 < binaryConv p0 x := by rw [binaryConv_p0_eq]; nlinarith [p0_pos, gam_pos, hxm.1]
      have hc1 : binaryConv p0 x < 1 := by
        have hc := binaryConv_mem_Icc_half p0_pos.le p0_lt_half.le hxm.1.le hxm.2.le
        linarith [hc.2]
      have h1 := ((hasDerivAt_h2Deriv hc0 hc1).comp x hlin).const_mul gam
      have h2 := hasDerivAt_h2Deriv hxm.1 (by linarith [hxm.2])
      exact (h1.sub h2).continuousAt.continuousWithinAt
    exact hcg.add (hcgd.mul (continuousOn_const.sub continuousOn_id))
  obtain ⟨d, hd_mem, hd_eq⟩ := intermediate_value_Icc hα0_lt_p0.le hcont_psi ⟨hpsi_neg.le, hpsi_pos.le⟩
  refine ⟨d, ⟨lt_of_lt_of_le hα0_pos hd_mem.1, ?_⟩, hd_eq⟩
  refine lt_of_le_of_ne hd_mem.2 ?_
  intro hEq; rw [hEq] at hd_eq; linarith

private noncomputable def dc : ℝ := Classical.choose exists_dc

private lemma dc_pos : 0 < dc := (Classical.choose_spec exists_dc).1.1
private lemma dc_lt_p0 : dc < p0 := (Classical.choose_spec exists_dc).1.2
private lemma dc_lt_half : dc < 1 / 2 := lt_trans dc_lt_p0 p0_lt_half
private lemma psi_dc : gFun dc + gDeriv dc * (p0 - dc) = 0 := (Classical.choose_spec exists_dc).2

private noncomputable def lam1 : ℝ := gFun dc / (p0 - dc)

private lemma lam1_pos : 0 < lam1 :=
  div_pos (gFun_pos dc_pos.le dc_lt_half) (sub_pos.mpr dc_lt_p0)

private lemma gDeriv_dc_eq : gDeriv dc = -lam1 := by
  have hp : p0 - dc ≠ 0 := (sub_pos.mpr dc_lt_p0).ne'
  have h := psi_dc
  unfold lam1
  field_simp [hp]
  linarith

private lemma gFun_dc_eq : gFun dc = lam1 * (p0 - dc) := by
  unfold lam1; field_simp [(sub_pos.mpr dc_lt_p0).ne']

/-- Global tangent lower bound: `g(α) ≥ lam1 * (p₀ - α)` for all `α ∈ [0, 1/2]`. -/
private theorem gFun_ge_tangent {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    lam1 * (p0 - α) ≤ gFun α := by
  let h : ℝ → ℝ := fun t => gFun t - lam1 * (p0 - t)
  have hh_dc : h dc = 0 := by dsimp [h]; linarith [gFun_dc_eq]
  have hh_cont : ContinuousOn h (Icc 0 (1 / 2)) :=
    gFun_continuousOn.sub (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
  have hh_deriv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt h (gDeriv t + lam1) t := by
    intro t ht
    have hd1 := hasDerivAt_gFun ht.1 ht.2
    have hd2 : HasDerivAt (fun x => lam1 * (p0 - x)) (-lam1) t := by
      have := ((hasDerivAt_id t).const_sub p0).const_mul lam1
      simpa using this
    convert hd1.sub hd2 using 1
    ring
  by_cases hle : α ≤ dc
  · have hanti : AntitoneOn h (Icc 0 dc) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 dc)
        (hh_cont.mono (Icc_subset_Icc_right dc_lt_half.le)) ?_ ?_
      · rw [interior_Icc]
        intro t ht
        exact (hh_deriv t ⟨ht.1, lt_trans ht.2 dc_lt_half⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hh_deriv t ⟨ht.1, lt_trans ht.2 dc_lt_half⟩).deriv]
        have hlt := gDeriv_strictMonoOn ⟨ht.1, lt_trans ht.2 dc_lt_half⟩ ⟨dc_pos, dc_lt_half⟩ ht.2
        linarith [gDeriv_dc_eq]
    have := hanti ⟨hα0, hle⟩ ⟨dc_pos.le, le_rfl⟩ hle
    dsimp [h] at this hh_dc; linarith
  · push Not at hle
    have hmono : MonotoneOn h (Icc dc (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc dc (1 / 2))
        (hh_cont.mono (Icc_subset_Icc_left dc_pos.le)) ?_ ?_
      · rw [interior_Icc]
        intro t ht
        exact (hh_deriv t ⟨lt_trans dc_pos ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hh_deriv t ⟨lt_trans dc_pos ht.1, ht.2⟩).deriv]
        have hlt := gDeriv_strictMonoOn ⟨dc_pos, dc_lt_half⟩ ⟨lt_trans dc_pos ht.1, ht.2⟩ ht.1
        linarith [gDeriv_dc_eq]
    have := hmono ⟨le_rfl, dc_lt_half.le⟩ ⟨hle.le, hα1⟩ hle.le
    dsimp [h] at this hh_dc; linarith

/-- Elementary quadratic bound `1 - h₂(1/2 - u) ≤ 6 u²` for `u ∈ [0, 1/4]`. -/
private lemma one_sub_binaryEntropy_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    1 - binaryEntropy (1 / 2 - u) ≤ 6 * u ^ 2 := by
  let F : ℝ → ℝ := fun t => 6 * t ^ 2 - (1 - binaryEntropy (1 / 2 - t))
  let F' : ℝ → ℝ := fun t => 12 * t - h2Deriv (1 / 2 - t)
  have hF0 : F 0 = 0 := by
    dsimp [F]; rw [sub_zero, InfoTheory.Known.binaryEntropy_half]; ring
  have hF'0 : F' 0 = 0 := by dsimp [F', h2Deriv]; norm_num
  have hderivF : ∀ t ∈ Icc (0 : ℝ) (1 / 4), HasDerivAt F (F' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x => 6 * x ^ 2) (12 * t) t := by
      have hd := (hasDerivAt_pow 2 t).const_mul (6 : ℝ)
      convert hd using 1; ring
    have hlin : HasDerivAt (fun x => 1 / 2 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun x => binaryEntropy (1 / 2 - x)) (-h2Deriv (1 / 2 - t)) t := by
      have hd := (hasDerivAt_binaryEntropy' (by linarith [ht.2]) (by linarith [ht.1])).comp t hlin
      have hfun : (binaryEntropy ∘ fun x => (1 : ℝ) / 2 - x) = (fun x => binaryEntropy (1 / 2 - x)) := rfl
      have hval : h2Deriv (1 / 2 - t) * -1 = -h2Deriv (1 / 2 - t) := by ring
      rwa [hfun, hval] at hd
    have h3 : HasDerivAt (fun x => 1 - binaryEntropy (1 / 2 - x)) (h2Deriv (1 / 2 - t)) t := by
      simpa using h2.const_sub (1 : ℝ)
    exact h1.sub h3
  have hderivF' : ∀ t ∈ Icc (0 : ℝ) (1 / 4),
      HasDerivAt F' (12 - 1 / ((1 / 2 - t) * (1 / 2 + t) * Real.log 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun x => 12 * x) 12 t := by
      simpa using (hasDerivAt_id t).const_mul (12 : ℝ)
    have hlin : HasDerivAt (fun x => 1 / 2 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 / 2 : ℝ)
    have h2 := (hasDerivAt_h2Deriv (by linarith [ht.2]) (by linarith [ht.1])).comp t hlin
    have hsub := h1.sub h2
    have hfun : ((fun x : ℝ => 12 * x) - h2Deriv ∘ fun x => (1 : ℝ) / 2 - x) = F' := by
      funext x; simp [F']
    have hval : 12 - -(1 / ((1 / 2 - t) * (1 - (1 / 2 - t)) * Real.log 2)) * -1 =
        12 - 1 / ((1 / 2 - t) * (1 / 2 + t) * Real.log 2) := by ring_nf
    rwa [hfun, hval] at hsub
  have hF'_nonneg : ∀ t ∈ Icc (0 : ℝ) (1 / 4), 0 ≤ F' t := by
    have hmono' : MonotoneOn F' (Icc 0 (1 / 4)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
        (fun t ht => (hderivF' t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderivF' t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hderivF' t ⟨ht.1.le, ht.2.le⟩).deriv]
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hprod : (3 / 16 : ℝ) ≤ (1 / 2 - t) * (1 / 2 + t) := by nlinarith [ht.1, ht.2]
      have hden_pos : 0 < (1 / 2 - t) * (1 / 2 + t) * Real.log 2 := by
        nlinarith [hprod, hlog2]
      rw [sub_nonneg, div_le_iff₀ hden_pos]
      nlinarith [hprod, hlog2]
    intro t ht
    have := hmono' ⟨le_rfl, by norm_num⟩ ht ht.1
    linarith [hF'0]
  have hmonoF : MonotoneOn F (Icc 0 (1 / 4)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
      (fun t ht => (hderivF t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderivF t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hderivF t (interior_subset ht)).deriv]; exact hF'_nonneg t (interior_subset ht))
  have := hmonoF ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  dsimp [F] at this hF0
  linarith

/-- Quantitative upper bound `lam1 ≤ 14 * gam`, with zero numerical approximation of `dc`. -/
private lemma lam1_le_fourteen_gam : lam1 ≤ 14 * gam := by
  have hα0 : 0 ≤ p0 - gam := by unfold p0 gam; norm_num
  have hα1 : p0 - gam ≤ 1 / 2 := by unfold p0 gam; norm_num
  have htan := gFun_ge_tangent hα0 hα1
  have hsub : p0 - (p0 - gam) = gam := by ring
  rw [hsub] at htan
  have hc := binaryConv_mem_Icc_half p0_pos.le p0_lt_half.le hα0 hα1
  have hle1 : binaryEntropy (binaryConv p0 (p0 - gam)) ≤ 1 :=
    InfoTheory.Known.binaryEntropy_le_one hc.1 (by linarith [hc.2])
  have heq : p0 - gam = 1 / 2 - (3 / 2 : ℝ) * gam := by unfold p0; ring
  have hquad := one_sub_binaryEntropy_le (u := (3 / 2 : ℝ) * gam)
    (by unfold gam; norm_num) (by unfold gam; norm_num)
  rw [← heq] at hquad
  have h1 : lam1 * gam ≤ 14 * gam ^ 2 := by
    unfold gFun at htan
    nlinarith [sq_nonneg gam]
  nlinarith [gam_pos]

/-- Quantitative ratio bound `((1 - gam²) / gam) * h₂'(p₀ ★ dc) < lam1`. -/
private lemma h2Deriv_conv_lt_gam : h2Deriv (binaryConv p0 dc) < gam * h2Deriv dc := by
  let A : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t)
  let F : ℝ → ℝ := fun t => A (gam * t) - gam * A t
  have hA_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt A (2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log h1
    have hd2 : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log h2
    convert hd1.sub hd2 using 1
    have hfac : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
    rw [hfac]; field_simp [h1, h2]; ring
  have hF_deriv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivAt F (2 * gam / (1 - (gam * t) ^ 2) - 2 * gam / (1 - t ^ 2)) t := by
    intro t ht
    have hgt : gam * t ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith [gam_pos, ht.1], by nlinarith [gam_pos, gam_lt_one, ht.1, ht.2]⟩
    have hlin : HasDerivAt (fun x => gam * x) gam t := by simpa using (hasDerivAt_id t).const_mul gam
    have h1 := (hA_deriv (gam * t) hgt).comp t hlin
    have h2 := (hA_deriv t ⟨by linarith [ht.1], ht.2⟩).const_mul gam
    have hsub := h1.sub h2
    have hfun : (A ∘ (fun x => gam * x) - fun y => gam * A y) = F := by
      funext x; simp [F]
    have hval : 2 / (1 - (gam * t) ^ 2) * gam - gam * (2 / (1 - t ^ 2)) =
        2 * gam / (1 - (gam * t) ^ 2) - 2 * gam / (1 - t ^ 2) := by ring
    rwa [hfun, hval] at hsub
  have hanti : StrictAntiOn F (Ico 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 1)
      (fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ico] at ht
    rw [(hF_deriv t ⟨ht.1.le, ht.2⟩).deriv]
    have hgt_lt : gam * t < t := by nlinarith [gam_lt_one, ht.1]
    have hgt_pos : 0 < gam * t := mul_pos gam_pos ht.1
    have hd1 : 0 < 1 - (gam * t) ^ 2 := by nlinarith [hgt_pos, hgt_lt, ht.2]
    have hd2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [sub_neg, div_lt_div_iff₀ hd1 hd2]
    have hsq : (gam * t) ^ 2 < t ^ 2 := by nlinarith [hgt_pos, hgt_lt]
    nlinarith [gam_pos]
  set u : ℝ := 1 - 2 * dc
  have hu0 : 0 < u := by dsimp [u]; linarith [dc_lt_half]
  have hu1 : u < 1 := by dsimp [u]; linarith [dc_pos]
  have hFu : F u < F 0 := hanti ⟨le_rfl, zero_lt_one⟩ ⟨hu0.le, hu1⟩ hu0
  have hF0 : F 0 = 0 := by dsimp [F, A]; simp
  have hAu : A u = Real.log (1 - dc) - Real.log dc := by
    dsimp [A, u]
    have h1 : 1 + (1 - 2 * dc) = 2 * (1 - dc) := by ring
    have h2 : 1 - (1 - 2 * dc) = 2 * dc := by ring
    rw [h1, h2, Real.log_mul (by norm_num) (by linarith [dc_lt_half]),
      Real.log_mul (by norm_num) dc_pos.ne']
    ring
  have hAgu : A (gam * u) = Real.log (1 - binaryConv p0 dc) - Real.log (binaryConv p0 dc) := by
    have hconv_u : 1 - 2 * binaryConv p0 dc = gam * u := one_sub_two_binaryConv_p0 dc
    have hc0 : 0 < binaryConv p0 dc := by rw [binaryConv_p0_eq]; nlinarith [p0_pos, gam_pos, dc_pos]
    have hc1 : binaryConv p0 dc < 1 / 2 := by
      have : 0 < gam * u := mul_pos gam_pos hu0; linarith
    dsimp [A]
    have h1 : 1 + gam * u = 2 * (1 - binaryConv p0 dc) := by linarith
    have h2 : 1 - gam * u = 2 * binaryConv p0 dc := by linarith
    rw [h1, h2, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) hc0.ne']
    ring
  unfold h2Deriv
  rw [← hAu, ← hAgu]
  have hlt : A (gam * u) < gam * A u := by dsimp [F] at hFu; linarith
  have := div_lt_div_of_pos_right hlt log_two_pos
  simpa [mul_div_assoc] using this

private lemma lam1_ratio_gt :
    ((1 - gam ^ 2) / gam) * h2Deriv (binaryConv p0 dc) < lam1 := by
  have h1 : lam1 = h2Deriv dc - gam * h2Deriv (binaryConv p0 dc) := by
    have h := gDeriv_dc_eq; unfold gDeriv at h; linarith
  have h2 := h2Deriv_conv_lt_gam
  rw [div_mul_eq_mul_div, div_lt_iff₀ gam_pos]
  nlinarith [gam_pos]

/-- Unscaled distortion `d₁` on `Bool × Fin 3` (`0 ↔ false`, `1 ↔ true`, `2 ↔ e`). -/
private def d1Unscaled (b : Bool) (xh : Fin 3) : ℝ :=
  match b, xh.val with
  | false, 0 => 0
  | false, 1 => 1
  | true, 0 => 1
  | true, 1 => 0
  | _, _ => 10

private lemma d1Unscaled_nonneg (b : Bool) (xh : Fin 3) : 0 ≤ d1Unscaled b xh := by
  cases b <;> fin_cases xh <;> norm_num [d1Unscaled]

/-- Joint distribution of `(B, Y')` for `B ~ Bern(1/2)` and `Y' = B ⊕ Z` (`Z ~ Bern(p₀)`). -/
private noncomputable def bscP0Joint : ProbDist (Bool × Bool) where
  pmf := fun by' => if by'.1 = by'.2 then (1 - p0) / 2 else p0 / 2
  nonneg := fun by' => by split_ifs <;> linarith [p0_pos, p0_lt_half]
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp
    ring

private lemma condEntropy_bool_eq_sum' {U : Type*} [Fintype U] (P : ProbDist (Bool × U)) :
    condEntropy P =
      ∑ u : U, P.snd.pmf u *
        binaryEntropy (if P.snd.pmf u = 0 then 0 else P.pmf (true, u) / P.snd.pmf u) := by
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hsum_u : P.pmf (true, u) + P.pmf (false, u) = P.snd.pmf u := by
    simp [ProbDist.snd]
  have hbool : (∑ b : Bool, negPLogP (P.pmf (b, u))) =
      negPLogP (P.pmf (true, u)) + negPLogP (P.pmf (false, u)) := by
    simp [add_comm]
  rw [hbool]
  by_cases hs : P.snd.pmf u = 0
  · have ht0 : P.pmf (true, u) = 0 := by linarith [P.nonneg (true, u), P.nonneg (false, u)]
    have hf0 : P.pmf (false, u) = 0 := by linarith [P.nonneg (true, u), P.nonneg (false, u)]
    simp [hs, ht0, hf0, negPLogP]
  · simp only [hs, ↓reduceIte]
    have hspos : 0 < P.snd.pmf u := lt_of_le_of_ne (P.snd.nonneg u) (Ne.symm hs)
    set q := P.pmf (true, u) / P.snd.pmf u
    have hq0 : 0 ≤ q := div_nonneg (P.nonneg (true, u)) hspos.le
    have hq1 : q ≤ 1 := (div_le_one hspos).mpr (by linarith [P.nonneg (false, u)])
    have htrue : P.pmf (true, u) = P.snd.pmf u * q := by dsimp [q]; field_simp [hs]
    have hfalse : P.pmf (false, u) = P.snd.pmf u * (1 - q) := by dsimp [q]; field_simp [hs]; linarith
    rw [htrue, hfalse, negPLogP_mul_nonneg' hspos.le hq0,
      negPLogP_mul_nonneg' hspos.le (by linarith)]
    unfold binaryEntropy; ring

/-- **Claim 2 (Lower Bound):** For any Markov chain `U — B — Y'` with `(B, Y') ~ bscP0Joint`
    and any decoder `g_dec : Fin kU × Bool → Fin 3`,
    `lam1 * (p₀ - E[d₁(B, g_dec(U, Y'))]) ≤ I(B; U | Y')`. -/
private theorem claim2_lower {kU : ℕ} (Q : ProbDist (Bool × Bool × Fin kU))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = bscP0Joint)
    (hmarkov : condMutualInfo (Q.map (fun t => (t.2.2, t.2.1, t.1))) = 0)
    (g_dec : Fin kU × Bool → Fin 3) :
    lam1 * (p0 - ∑ t : Bool × Bool × Fin kU, Q.pmf t * d1Unscaled t.1 (g_dec (t.2.2, t.2.1))) ≤
      condMutualInfo (Q.map (fun t => (t.1, t.2.2, t.2.1))) := by
  classical
  -- Step 1: Express `I(B; U | Y') = condEntropy P_YU - condEntropy P_BU`.
  let P_BU : ProbDist (Bool × Fin kU) := Q.map (fun t => (t.1, t.2.2))
  let P_YU : ProbDist (Bool × Fin kU) := Q.map (fun t => (t.2.1, t.2.2))
  have hPU_eq : P_YU.snd = P_BU.snd := by
    refine probDist_ext fun u => ?_
    change ∑ y : Bool, P_YU.pmf (y, u) = ∑ b : Bool, P_BU.pmf (b, u)
    simp only [P_YU, P_BU, InfoTheory.Known.map_yz_pmf, InfoTheory.Known.map_xz_pmf]
    exact Finset.sum_comm
  have hB_unif : (Q.map (fun t => t.1)) = ProbDist.uniform := by
    refine probDist_ext fun b => ?_
    have h1 : Q.map (fun t => t.1) = (Q.map (fun t => (t.1, t.2.1))).map Prod.fst := by
      rw [map_comp_eq]; rfl
    rw [h1, hmarg]
    cases b <;> simp [ProbDist.map, ProbDist.uniform, bscP0Joint, Fintype.sum_prod_type] <;> ring
  have hY_unif : (Q.map (fun t => t.2.1)) = ProbDist.uniform := by
    refine probDist_ext fun y => ?_
    have h1 : Q.map (fun t => t.2.1) = (Q.map (fun t => (t.1, t.2.1))).map Prod.snd := by
      rw [map_comp_eq]; rfl
    rw [h1, hmarg]
    cases y <;> simp [ProbDist.map, ProbDist.uniform, bscP0Joint, Fintype.sum_prod_type] <;> ring
  have hcmi_eq : condMutualInfo (Q.map (fun t => (t.1, t.2.2, t.2.1))) =
      condEntropy P_YU - condEntropy P_BU := by
    let e1 : (Bool × Bool × Fin kU) ≃ (Fin kU × Bool × Bool) :=
      { toFun := fun t => (t.2.2, t.2.1, t.1)
        invFun := fun t => (t.2.2, t.2.1, t.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    let e2 : (Bool × Bool × Fin kU) ≃ (Bool × Fin kU × Bool) :=
      { toFun := fun t => (t.1, t.2.2, t.2.1)
        invFun := fun t => (t.1, t.2.2, t.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    set R1 := Q.map (fun t => (t.2.2, t.2.1, t.1))
    set R2 := Q.map (fun t => (t.1, t.2.2, t.2.1))
    have hH1 : shannonEntropy R1 = shannonEntropy Q := shannonEntropy_map_equiv e1 Q
    have hH2 : shannonEntropy R2 = shannonEntropy Q := shannonEntropy_map_equiv e2 Q
    have hR1_xz : shannonEntropy (R1.map (fun t => (t.1, t.2.2))) = shannonEntropy P_BU := by
      have : R1.map (fun t => (t.1, t.2.2)) = P_BU.map Prod.swap := by
        dsimp only [R1, P_BU]; rw [map_comp_eq, map_comp_eq]; rfl
      rw [this, shannonEntropy_swap]
    have hR1_yz : shannonEntropy (R1.map (fun t => (t.2.1, t.2.2))) = shannonEntropy (Q.map (fun t => (t.1, t.2.1))) := by
      have : R1.map (fun t => (t.2.1, t.2.2)) = (Q.map (fun t => (t.1, t.2.1))).map Prod.swap := by
        dsimp only [R1]; rw [map_comp_eq, map_comp_eq]; rfl
      rw [this, shannonEntropy_swap]
    have hR2_xz : R2.map (fun t => (t.1, t.2.2)) = Q.map (fun t => (t.1, t.2.1)) := by
      dsimp only [R2]; rw [map_comp_eq]; rfl
    have hR2_yz : shannonEntropy (R2.map (fun t => (t.2.1, t.2.2))) = shannonEntropy P_YU := by
      have : R2.map (fun t => (t.2.1, t.2.2)) = P_YU.map Prod.swap := by
        dsimp only [R2, P_YU]; rw [map_comp_eq, map_comp_eq]; rfl
      rw [this, shannonEntropy_swap]
    have hR1_z : R1.map (fun t => t.2.2) = Q.map (fun t => t.1) := by
      dsimp only [R1]; rw [map_comp_eq]; rfl
    have hR2_z : R2.map (fun t => t.2.2) = Q.map (fun t => t.2.1) := by
      dsimp only [R2]; rw [map_comp_eq]; rfl
    have hm1 : shannonEntropy (R1.map (fun t => (t.1, t.2.2))) +
        shannonEntropy (R1.map (fun t => (t.2.1, t.2.2))) -
        shannonEntropy R1 - shannonEntropy (R1.map (fun t => t.2.2)) = 0 := hmarkov
    rw [hR1_xz, hR1_yz, hH1, hR1_z, hB_unif] at hm1
    have hm2 : condMutualInfo R2 =
        shannonEntropy (R2.map (fun t => (t.1, t.2.2))) +
        shannonEntropy (R2.map (fun t => (t.2.1, t.2.2))) -
        shannonEntropy R2 - shannonEntropy (R2.map (fun t => t.2.2)) := rfl
    rw [hm2, hR2_xz, hR2_yz, hH2, hR2_z, hY_unif]
    unfold condEntropy
    rw [hPU_eq]
    linarith
  -- Step 2: Use Markovity `Q(b, y, u) = P_BU(b, u) * W(b, y)` where `W(b, y) = if b = y then 1 - p0 else p0`.
  have hQ_factor : ∀ b y u, Q.pmf (b, y, u) = P_BU.pmf (b, u) * (if b = y then 1 - p0 else p0) := by
    intro b y u
    set R1 := Q.map (fun t => (t.2.2, t.2.1, t.1))
    have hci := (condMutualInfo_eq_zero_iff R1).mp hmarkov
    have hR1_pmf : R1.pmf (u, y, b) = Q.pmf (b, y, u) := by
      let e1 : (Bool × Bool × Fin kU) ≃ (Fin kU × Bool × Bool) :=
        { toFun := fun t => (t.2.2, t.2.1, t.1)
          invFun := fun t => (t.2.2, t.2.1, t.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      change (Q.map e1).pmf (u, y, b) = _
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (e1.symm (u, y, b))]
      · simp [e1]
      · intro a _ hne
        have : e1 a ≠ (u, y, b) := fun h => hne (e1.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR1_z : (R1.map (fun t => t.2.2)).pmf b = 1 / 2 := by
      have : R1.map (fun t => t.2.2) = Q.map (fun t => t.1) := by dsimp [R1]; rw [map_comp_eq]; rfl
      rw [this, hB_unif]; simp [ProbDist.uniform]
    have hR1_xz : (R1.map (fun t => (t.1, t.2.2))).pmf (u, b) = P_BU.pmf (b, u) := by
      have : R1.map (fun t => (t.1, t.2.2)) = P_BU.map Prod.swap := by
        dsimp [R1, P_BU]; rw [map_comp_eq, map_comp_eq]; rfl
      rw [this]
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (b, u)]
      · simp
      · intro a _ hne
        have : a.swap ≠ (u, b) := fun h => hne (by
          rcases a with ⟨a1, a2⟩; simp only [Prod.swap, Prod.mk.injEq] at h
          exact Prod.ext h.2 h.1)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR1_yz : (R1.map (fun t => (t.2.1, t.2.2))).pmf (y, b) =
        if b = y then (1 - p0) / 2 else p0 / 2 := by
      have : R1.map (fun t => (t.2.1, t.2.2)) = bscP0Joint.map Prod.swap := by
        rw [← hmarg]; dsimp [R1]; rw [map_comp_eq, map_comp_eq]; rfl
      rw [this]
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (b, y)]
      · simp [bscP0Joint]
      · intro a _ hne
        have : a.swap ≠ (y, b) := fun h => hne (by
          rcases a with ⟨a1, a2⟩; simp only [Prod.swap, Prod.mk.injEq] at h
          exact Prod.ext h.2 h.1)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hval := congrArg (fun D : ProbDist (Fin kU × Bool × Bool) => D.pmf (u, y, b)) hci
    change R1.pmf (u, y, b) = if (R1.map (fun t => t.2.2)).pmf b = 0 then 0 else
      (R1.map (fun t => (t.1, t.2.2))).pmf (u, b) *
      (R1.map (fun t => (t.2.1, t.2.2))).pmf (y, b) /
      (R1.map (fun t => t.2.2)).pmf b at hval
    rw [hR1_pmf, hR1_z, hR1_xz, hR1_yz] at hval
    rw [hval]
    split_ifs <;> linarith
  -- Step 3: Compute `P_YU.pmf (true, u)` in terms of `P_BU.pmf (true, u)`.
  have hPYU_true : ∀ u : Fin kU,
      P_YU.pmf (true, u) = P_BU.pmf (true, u) * (1 - p0) + P_BU.pmf (false, u) * p0 := by
    intro u
    change (Q.map (fun t => (t.2.1, t.2.2))).pmf (true, u) = _
    rw [InfoTheory.Known.map_yz_pmf, Fintype.sum_bool, hQ_factor, hQ_factor]
    simp
  -- Step 4: Termwise bound for each `u : Fin kU`.
  rw [hcmi_eq, condEntropy_bool_eq_sum' P_YU, condEntropy_bool_eq_sum' P_BU, hPU_eq,
    ← Finset.sum_sub_distrib]
  have hdist_sum : lam1 * (p0 - ∑ t : Bool × Bool × Fin kU, Q.pmf t * d1Unscaled t.1 (g_dec (t.2.2, t.2.1))) =
      ∑ u : Fin kU, lam1 * (P_BU.snd.pmf u * p0 -
        ∑ b : Bool, ∑ y : Bool, Q.pmf (b, y, u) * d1Unscaled b (g_dec (u, y))) := by
    have hsum1 : ∑ u : Fin kU, P_BU.snd.pmf u * p0 = p0 := by
      rw [← Finset.sum_mul, P_BU.snd.sum_one, one_mul]
    have hsum2 : ∑ t : Bool × Bool × Fin kU, Q.pmf t * d1Unscaled t.1 (g_dec (t.2.2, t.2.1)) =
        ∑ u : Fin kU, ∑ b : Bool, ∑ y : Bool, Q.pmf (b, y, u) * d1Unscaled b (g_dec (u, y)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      trans (∑ b : Bool, ∑ u : Fin kU, ∑ y : Bool, Q.pmf (b, y, u) * d1Unscaled b (g_dec (u, y)))
      · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum1, hsum2]
  rw [hdist_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hu : P_BU.snd.pmf u = 0
  · have hbt : P_BU.pmf (true, u) = 0 := by
      have : P_BU.pmf (true, u) + P_BU.pmf (false, u) = 0 := by simpa [ProbDist.snd] using hu
      linarith [P_BU.nonneg (true, u), P_BU.nonneg (false, u)]
    have hbf : P_BU.pmf (false, u) = 0 := by
      have : P_BU.pmf (true, u) + P_BU.pmf (false, u) = 0 := by simpa [ProbDist.snd] using hu
      linarith [P_BU.nonneg (true, u), P_BU.nonneg (false, u)]
    have hq0 : ∀ b y, Q.pmf (b, y, u) = 0 := fun b y => by
      rw [hQ_factor]; cases b <;> simp [hbt, hbf]
    simp [hu, hq0]
  · simp only [hu, ↓reduceIte]
    have hu_pos : 0 < P_BU.snd.pmf u := lt_of_le_of_ne (P_BU.snd.nonneg u) (Ne.symm hu)
    set q := P_BU.pmf (true, u) / P_BU.snd.pmf u
    have hsum_u : P_BU.pmf (true, u) + P_BU.pmf (false, u) = P_BU.snd.pmf u := by
      simp [ProbDist.snd]
    have hq0 : 0 ≤ q := div_nonneg (P_BU.nonneg (true, u)) hu_pos.le
    have hq1 : q ≤ 1 := (div_le_one hu_pos).mpr (by linarith [P_BU.nonneg (false, u)])
    have hbt : P_BU.pmf (true, u) = P_BU.snd.pmf u * q := by dsimp [q]; field_simp [hu]
    have hbf : P_BU.pmf (false, u) = P_BU.snd.pmf u * (1 - q) := by dsimp [q]; field_simp [hu]; linarith
    have hconv_u : P_YU.pmf (true, u) / P_BU.snd.pmf u = binaryConv p0 q := by
      rw [hPYU_true, hbt, hbf]
      unfold binaryConv
      field_simp [hu]; ring
    rw [hconv_u]
    set α := min q (1 - q)
    have hα0 : 0 ≤ α := le_min hq0 (by linarith)
    have hα1 : α ≤ 1 / 2 := by
      by_cases h : q ≤ 1 / 2
      · exact le_trans (min_le_left _ _) h
      · exact le_trans (min_le_right _ _) (by linarith)
    have hdiff_eq : P_BU.snd.pmf u * binaryEntropy (binaryConv p0 q) -
        P_BU.snd.pmf u * binaryEntropy q = P_BU.snd.pmf u * gFun α := by
      unfold gFun
      by_cases h : q ≤ 1 / 2
      · have hα : α = q := min_eq_left (by linarith)
        rw [hα]; ring
      · have hα : α = 1 - q := min_eq_right (by linarith)
        rw [hα, binaryConv_comm p0 (1 - q), binaryConv_one_sub_left, binaryConv_comm q p0,
          ← InfoTheory.Known.binaryEntropy_symm, ← InfoTheory.Known.binaryEntropy_symm]
        ring
    rw [hdiff_eq]
    -- Lower-bound distortion at `u` by replacing `2` (`e`) with `0` (`false`).
    let f : Bool → Bool := fun y => g_dec (u, y) == 1
    have hd_ge_f : ∀ b y, (if b = f y then (0 : ℝ) else 1) ≤ d1Unscaled b (g_dec (u, y)) := by
      intro b y
      have hcases : ∀ xh : Fin 3, (if b = (xh == 1) then (0 : ℝ) else 1) ≤ d1Unscaled b xh := by
        intro xh; cases b <;> fin_cases xh <;> norm_num [d1Unscaled]
      exact hcases (g_dec (u, y))
    have hdist_u : P_BU.snd.pmf u *
        (q * (if true = f true then 0 else 1) * (1 - p0) +
         q * (if true = f false then 0 else 1) * p0 +
         (1 - q) * (if false = f true then 0 else 1) * p0 +
         (1 - q) * (if false = f false then 0 else 1) * (1 - p0)) ≤
        ∑ b : Bool, ∑ y : Bool, Q.pmf (b, y, u) * d1Unscaled b (g_dec (u, y)) := by
      have h1 : ∑ b : Bool, ∑ y : Bool, Q.pmf (b, y, u) * (if b = f y then (0 : ℝ) else 1) ≤
          ∑ b : Bool, ∑ y : Bool, Q.pmf (b, y, u) * d1Unscaled b (g_dec (u, y)) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hd_ge_f b y) (Q.nonneg _)
      refine le_trans ?_ h1
      simp only [Fintype.sum_bool, hQ_factor, hbt, hbf]
      simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      linarith
    have htan := gFun_ge_tangent hα0 hα1
    have hg_nonneg : 0 ≤ gFun α := by
      rcases hα1.eq_or_lt with hhalf | hlt
      · rw [hhalf]; unfold gFun; rw [binaryConv_half_right]; ring_nf; exact le_rfl
      · exact (gFun_pos hα0 hlt).le
    cases hf0 : f false <;> cases hf1 : f true
    · -- constant `false`: distortion ≥ q ≥ α
      simp only [hf0, hf1, ↓reduceIte, Bool.true_eq_false, mul_zero,
        mul_one, zero_mul, add_zero, zero_add] at hdist_u
      have hdist_u' : P_BU.snd.pmf u * q ≤ ∑ b : Bool, ∑ y : Bool, Q.pmf (b, y, u) * d1Unscaled b (g_dec (u, y)) := by
        linarith
      have hαq : P_BU.snd.pmf u * α ≤ P_BU.snd.pmf u * q :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hu_pos.le
      have hsub : P_BU.snd.pmf u * p0 - ∑ b : Bool, ∑ y : Bool, Q.pmf (b, y, u) * d1Unscaled b (g_dec (u, y)) ≤
          P_BU.snd.pmf u * (p0 - α) := by linarith
      calc lam1 * (P_BU.snd.pmf u * p0 - ∑ b : Bool, ∑ y : Bool, Q.pmf (b, y, u) * d1Unscaled b (g_dec (u, y)))
          ≤ lam1 * (P_BU.snd.pmf u * (p0 - α)) := mul_le_mul_of_nonneg_left hsub lam1_pos.le
        _ = P_BU.snd.pmf u * (lam1 * (p0 - α)) := by ring
        _ ≤ P_BU.snd.pmf u * gFun α := mul_le_mul_of_nonneg_left htan hu_pos.le
    · -- identity `f y = y`: distortion ≥ p₀
      simp only [hf0, hf1, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, mul_zero,
        mul_one, zero_mul, add_zero, zero_add] at hdist_u
      have hdist_u' : P_BU.snd.pmf u * p0 ≤ ∑ b : Bool, ∑ y : Bool, Q.pmf (b, y, u) * d1Unscaled b (g_dec (u, y)) := by
        linarith
      nlinarith [lam1_pos, hu_pos, hg_nonneg]
    · -- negation `f y = !y`: distortion ≥ 1 - p₀ > p₀
      simp only [hf0, hf1, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, mul_zero,
        mul_one, zero_mul, add_zero, zero_add] at hdist_u
      have hdist_u' : P_BU.snd.pmf u * (1 - p0) ≤ ∑ b : Bool, ∑ y : Bool, Q.pmf (b, y, u) * d1Unscaled b (g_dec (u, y)) := by
        linarith
      have hle_p0 : P_BU.snd.pmf u * p0 ≤ P_BU.snd.pmf u * (1 - p0) :=
        mul_le_mul_of_nonneg_left (by linarith [p0_lt_half]) hu_pos.le
      nlinarith [lam1_pos, hu_pos, hg_nonneg]
    · -- constant `true`: distortion ≥ 1 - q ≥ α
      simp only [hf0, hf1, ↓reduceIte, Bool.false_eq_true, mul_zero,
        mul_one, zero_mul, add_zero, zero_add] at hdist_u
      have hdist_u' : P_BU.snd.pmf u * (1 - q) ≤ ∑ b : Bool, ∑ y : Bool, Q.pmf (b, y, u) * d1Unscaled b (g_dec (u, y)) := by
        linarith
      have hα1q : P_BU.snd.pmf u * α ≤ P_BU.snd.pmf u * (1 - q) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hu_pos.le
      have hsub : P_BU.snd.pmf u * p0 - ∑ b : Bool, ∑ y : Bool, Q.pmf (b, y, u) * d1Unscaled b (g_dec (u, y)) ≤
          P_BU.snd.pmf u * (p0 - α) := by linarith
      calc lam1 * (P_BU.snd.pmf u * p0 - ∑ b : Bool, ∑ y : Bool, Q.pmf (b, y, u) * d1Unscaled b (g_dec (u, y)))
          ≤ lam1 * (P_BU.snd.pmf u * (p0 - α)) := mul_le_mul_of_nonneg_left hsub lam1_pos.le
        _ = P_BU.snd.pmf u * (lam1 * (p0 - α)) := by ring
        _ ≤ P_BU.snd.pmf u * gFun α := mul_le_mul_of_nonneg_left htan hu_pos.le

end Claim2

/-! ### Section 4: The `4 × 3 × 3` Source `(srcP, srcD, D0)`, `R_WZ(D0) = lamStar / 8`, and Interiority -/

section CounterexampleSource

private noncomputable def sigA : ℝ := lam1 * Real.sqrt (p0 * (1 - p0) / 2)
private noncomputable def sigB : ℝ := h2Deriv (binaryConv p0 dc) * Real.sqrt (p0 * (1 - p0) / 2)
private noncomputable def tau : ℝ := 1400 * sigB
private noncomputable def w0 : ℝ := lamStar / lam1
private noncomputable def C0 : ℝ := w0 - p0 - 2 * tau / lam1
private noncomputable def D0 : ℝ := (3 / 4 * w0 + p0 + C0) / 2

private lemma sqrt_p0_var_pos : 0 < Real.sqrt (p0 * (1 - p0) / 2) :=
  Real.sqrt_pos.mpr (by nlinarith [p0_pos, p0_lt_half])

private lemma sqrt_p0_var_lt_half : Real.sqrt (p0 * (1 - p0) / 2) < 1 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  nlinarith [p0_pos, p0_lt_half, sq_nonneg (p0 - 1 / 2)]

private lemma h2Deriv_conv_dc_pos : 0 < h2Deriv (binaryConv p0 dc) := by
  have hc0 : 0 < binaryConv p0 dc := by rw [binaryConv_p0_eq]; nlinarith [p0_pos, gam_pos, dc_pos]
  have hc1 : binaryConv p0 dc < 1 / 2 := by
    have := one_sub_two_binaryConv_p0 dc
    have : 0 < gam * (1 - 2 * dc) := mul_pos gam_pos (by linarith [dc_lt_half])
    linarith
  exact h2Deriv_pos hc0 hc1

private lemma sigB_pos : 0 < sigB := mul_pos h2Deriv_conv_dc_pos sqrt_p0_var_pos
private lemma sigA_pos : 0 < sigA := mul_pos lam1_pos sqrt_p0_var_pos
private lemma tau_pos : 0 < tau := mul_pos (by norm_num) sigB_pos

private lemma sigA_over_sigB : ((1 - gam ^ 2) / gam) * sigB < sigA := by
  unfold sigA sigB
  have h := lam1_ratio_gt
  have hs := sqrt_p0_var_pos
  nlinarith

private lemma w0_gt_3500 : (3500 : ℝ) < w0 := by
  unfold w0
  rw [lt_div_iff₀ lam1_pos]
  have h1 := lamStar_gt_half
  have h2 := lam1_le_fourteen_gam
  unfold gam at h2
  nlinarith

private lemma w0_pos : 0 < w0 := by linarith [w0_gt_3500]

private lemma two_tau_div_lam1_lt_one : 2 * tau / lam1 < 1 := by
  rw [div_lt_one lam1_pos]
  have h1 : tau = 1400 * sigB := rfl
  have h2 := sigA_over_sigB
  have h3 : sigA < lam1 / 2 := by
    unfold sigA; nlinarith [lam1_pos, sqrt_p0_var_lt_half]
  have h4 : (99999 : ℝ) * sigB < sigA := by
    have : (99999 : ℝ) ≤ (1 - gam ^ 2) / gam := by unfold gam; norm_num
    nlinarith [sigB_pos]
  nlinarith [sigB_pos]

private lemma C0_gt_3498 : (3498 : ℝ) < C0 := by
  unfold C0
  linarith [w0_gt_3500, p0_lt_half, two_tau_div_lam1_lt_one]

private lemma C0_pos : 0 < C0 := by linarith [C0_gt_3498]

private lemma tau_identity : (lamStar - lam1 * (p0 + C0)) / 2 = tau := by
  unfold C0 w0
  field_simp [lam1_pos.ne']
  ring

private lemma rwz_identity : (lamStar + lam1 * (p0 + C0)) / 2 - lam1 * D0 = lamStar / 8 := by
  unfold D0 w0
  field_simp [lam1_pos.ne']
  ring

/-- Encoding of `X = (S, B) ∈ Bool × Bool` as `Fin 4`:
    `0 ↔ (false, false)`, `1 ↔ (false, true)`, `2 ↔ (true, false)`, `3 ↔ (true, true)`. -/
private def xS (x : Fin 4) : Bool := decide (2 ≤ x.val)
private def xB (x : Fin 4) : Bool := decide (x.val % 2 = 1)
private def mkX (s b : Bool) : Fin 4 :=
  match s, b with
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

/-- Encoding of `Y ∈ {(0, 0), (1, 0), (1, 1)}` as `Fin 3`:
    `0 ↔ (S=0, 0)`, `1 ↔ (S=1, Y'=false)`, `2 ↔ (S=1, Y'=true)`. -/
private def yS (y : Fin 3) : Bool := decide (y.val ≠ 0)
private def yBit (y : Fin 3) : Bool := decide (y.val = 2)
private def mkY1 (y' : Bool) : Fin 3 := if y' then 2 else 1

private noncomputable def srcPmf (xy : Fin 4 × Fin 3) : ℝ :=
  match xy.1.val, xy.2.val with
  | 0, 0 => 1 / 4
  | 1, 0 => 1 / 4
  | 2, 1 => (1 - p0) / 4
  | 2, 2 => p0 / 4
  | 3, 1 => p0 / 4
  | 3, 2 => (1 - p0) / 4
  | _, _ => 0

private noncomputable def srcP : ProbDist (Fin 4 × Fin 3) where
  pmf := srcPmf
  nonneg := fun ⟨x, y⟩ => by
    fin_cases x <;> fin_cases y <;> simp only [srcPmf, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      linarith [p0_pos, p0_lt_half]
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, srcPmf, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num; ring

private noncomputable def srcDistFun (x : Fin 4) (xh : Fin 3) : ℝ :=
  if xS x = false then w0 * d0Unscaled (xB x) xh
  else C0 + d1Unscaled (xB x) xh

private noncomputable def srcD : Distortion (Fin 4) (Fin 3) where
  dist := srcDistFun
  nonneg := fun x xh => by
    unfold srcDistFun
    split_ifs
    · exact mul_nonneg w0_pos.le (d0Unscaled_nonneg _ _)
    · exact add_nonneg C0_pos.le (d1Unscaled_nonneg _ _)

/-- Exact conditional mutual information splitting for our coupled source:
    since `S` is a deterministic function of `Y` (and of `X`),
    `I(X; U | Y) = (1/2) I(B; U | S=0) + (1/2) I(B; U | Y', S=1)`. -/
private lemma src_wynerZivRate_ge : lamStar / 8 ≤ wynerZivRate srcP srcD D0 := by
  classical
  -- Show the defining set is nonempty via a witness `(kU=2, U=B)`? No, wait: `D0 > C0/2`, so `U=B` is feasible!
  -- Actually we can just prove `le_csInf` once we have nonemptiness; let's first prove the lower bound for every element!
  suffices hforall : ∀ (kU : ℕ) (Q : ProbDist (Fin 4 × Fin 3 × Fin kU)) (g : Fin kU × Fin 3 → Fin 3),
      0 < kU →
      Q.map (fun t => (t.1, t.2.1)) = srcP →
      condMutualInfo (Q.map (fun t => (t.2.2, t.2.1, t.1))) = 0 →
      (∑ t : Fin 4 × Fin 3 × Fin kU, Q.pmf t * srcD.dist t.1 (g (t.2.2, t.2.1))) ≤ D0 →
      lamStar / 8 ≤ condMutualInfo (Q.map (fun t => (t.1, t.2.2, t.2.1))) by
    -- Build a trivial feasible witness `U = B, g(u, y) = u` with distortion `C0 / 2 ≤ D0` to show nonemptiness.
    let Qwit : ProbDist (Fin 4 × Fin 3 × Fin 2) :=
      { pmf := fun t => if t.2.2 = (if xB t.1 then 1 else 0) then srcP.pmf (t.1, t.2.1) else 0
        nonneg := fun t => by by_cases h : t.2.2 = (if xB t.1 then 1 else 0) <;> simp [h, srcP.nonneg]
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
          trans (∑ x : Fin 4, ∑ y : Fin 3, srcP.pmf (x, y))
          · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            cases xB x <;> simp
          · rw [← Fintype.sum_prod_type]; exact srcP.sum_one }
    have hQwit_marg : Qwit.map (fun t => (t.1, t.2.1)) = srcP := by
      refine probDist_ext fun ⟨x, y⟩ => ?_
      unfold ProbDist.map Qwit; dsimp only
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
        · simp only [↓reduceIte, Fin.sum_univ_two]
          cases xB x <;> simp
        · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [hy']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hx'
        rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hQwit_markov : condMutualInfo (Qwit.map (fun t => (t.2.2, t.2.1, t.1))) = 0 := by
      rw [condMutualInfo_eq_zero_iff]
      set R := Qwit.map (fun t => (t.2.2, t.2.1, t.1))
      have hR_pmf : ∀ u y x, R.pmf (u, y, x) = Qwit.pmf (x, y, u) := by
        intro u y x
        let e : (Fin 4 × Fin 3 × Fin 2) ≃ (Fin 2 × Fin 3 × Fin 4) :=
          { toFun := fun t => (t.2.2, t.2.1, t.1)
            invFun := fun t => (t.2.2, t.2.1, t.1)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        change (Qwit.map e).pmf (u, y, x) = _
        unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single (e.symm (u, y, x))]
        · simp [e]
        · intro a _ hne
          have : e a ≠ (u, y, x) := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR_z : ∀ x, (R.map (fun t => t.2.2)).pmf x = 1 / 4 := by
        intro x
        rw [InfoTheory.Known.map_z_pmf]
        simp_rw [hR_pmf]
        fin_cases x <;> simp [Fin.sum_univ_two, Fin.sum_univ_three, Qwit, xB, srcP, srcPmf] <;> ring
      have hR_xz : ∀ u x, (R.map (fun t => (t.1, t.2.2))).pmf (u, x) =
          if u = (if xB x then 1 else 0) then 1 / 4 else 0 := by
        intro u x
        rw [InfoTheory.Known.map_xz_pmf]
        simp_rw [hR_pmf]
        fin_cases x <;> fin_cases u <;> simp [Fin.sum_univ_three, Qwit, xB, srcP, srcPmf] <;> ring
      have hR_yz : ∀ y x, (R.map (fun t => (t.2.1, t.2.2))).pmf (y, x) = srcP.pmf (x, y) := by
        intro y x
        rw [InfoTheory.Known.map_yz_pmf]
        simp_rw [hR_pmf]
        rw [Fin.sum_univ_two]
        dsimp only [Qwit]
        cases xB x <;> simp
      refine probDist_ext fun ⟨u, y, x⟩ => ?_
      change R.pmf (u, y, x) = if (R.map (fun t => t.2.2)).pmf x = 0 then 0 else
        (R.map (fun t => (t.1, t.2.2))).pmf (u, x) *
        (R.map (fun t => (t.2.1, t.2.2))).pmf (y, x) /
        (R.map (fun t => t.2.2)).pmf x
      rw [hR_pmf, hR_z, hR_xz, hR_yz]
      dsimp only [Qwit]
      have h14 : ¬ ((1 : ℝ) / 4 = 0) := by norm_num
      rw [ite_eq_right h14]
      by_cases h : u = (if xB x then 1 else 0) <;> simp [h] <;> ring
    let gwit : Fin 2 × Fin 3 → Fin 3 := fun uy => if uy.1 = 1 then 1 else 0
    have hQwit_dist : (∑ t : Fin 4 × Fin 3 × Fin 2, Qwit.pmf t * srcD.dist t.1 (gwit (t.2.2, t.2.1))) = C0 / 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Qwit, srcP, srcPmf, srcD,
        srcDistFun, gwit, xS, xB, d0Unscaled, d1Unscaled]
      ring
    have hne : { r : ℝ | ∃ (kU : ℕ) (Q : ProbDist (Fin 4 × Fin 3 × Fin kU)) (g : Fin kU × Fin 3 → Fin 3),
        0 < kU ∧ Q.map (fun t => (t.1, t.2.1)) = srcP ∧
        condMutualInfo (Q.map (fun t => (t.2.2, t.2.1, t.1))) = 0 ∧
        (∑ t : Fin 4 × Fin 3 × Fin kU, Q.pmf t * srcD.dist t.1 (g (t.2.2, t.2.1))) ≤ D0 ∧
        r = condMutualInfo (Q.map (fun t => (t.1, t.2.2, t.2.1))) }.Nonempty := by
      refine ⟨_, 2, Qwit, gwit, by norm_num, hQwit_marg, hQwit_markov, ?_, rfl⟩
      rw [hQwit_dist]; unfold D0; linarith [w0_pos, p0_pos]
    unfold wynerZivRate
    refine le_csInf hne ?_
    rintro r ⟨kU, Q, g, hk, hm, hmk, hd, rfl⟩
    exact hforall kU Q g hk hm hmk hd
  -- Now prove the lower bound for an arbitrary feasible `(kU, Q, g)`.
  intro kU Q g hk hmarg hmarkov hdist
  -- First record support of `Q`: `Q.pmf (x, y, u) = 0` whenever `srcP.pmf (x, y) = 0`.
  have hQ_supp : ∀ x y u, srcP.pmf (x, y) = 0 → Q.pmf (x, y, u) = 0 := by
    intro x y u h0
    have hsum : ∑ u' : Fin kU, Q.pmf (x, y, u') = 0 := by
      have hm := congrArg (fun D : ProbDist (Fin 4 × Fin 3) => D.pmf (x, y)) hmarg
      rw [h0] at hm
      unfold ProbDist.map at hm; dsimp only at hm
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x] at hm
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single y] at hm
        · simpa using hm
        · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [hy']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hx'
        rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hle : Q.pmf (x, y, u) ≤ ∑ u' : Fin kU, Q.pmf (x, y, u') :=
      Finset.single_le_sum (fun u' _ => Q.nonneg (x, y, u')) (Finset.mem_univ u)
    linarith [Q.nonneg (x, y, u)]
  have hQ_xy : ∀ x y, ∑ u : Fin kU, Q.pmf (x, y, u) = srcP.pmf (x, y) := by
    intro x y
    have hm := congrArg (fun D : ProbDist (Fin 4 × Fin 3) => D.pmf (x, y)) hmarg
    unfold ProbDist.map at hm; dsimp only at hm
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x] at hm
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single y] at hm
      · simpa using hm
      · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hx'
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Sub-distribution `Q0` on `Bool × Fin kU` conditioned on `S = 0` (`y = 0`).
  let Q0 : ProbDist (Bool × Fin kU) :=
    { pmf := fun bu => 2 * Q.pmf (mkX false bu.1, 0, bu.2)
      nonneg := fun bu => mul_nonneg (by norm_num) (Q.nonneg _)
      sum_one := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        dsimp only
        rw [← Finset.mul_sum, ← Finset.mul_sum, hQ_xy, hQ_xy]
        simp [mkX, srcP, srcPmf]; norm_num }
  have hQ0_B : ∀ b : Bool, Q0.fst.pmf b = 1 / 2 := by
    intro b
    change ∑ u : Fin kU, 2 * Q.pmf (mkX false b, 0, u) = 1 / 2
    rw [← Finset.mul_sum, hQ_xy]
    cases b <;> simp [mkX, srcP, srcPmf] <;> norm_num
  -- Push `Q0` forward through `g(·, 0)` to `Q0hat` on `Bool × Fin 3`.
  let Q0hat : ProbDist (Bool × Fin 3) := Q0.map (fun bu => (bu.1, g (bu.2, 0)))
  have hQ0hat_B : ∀ b : Bool, Q0hat.fst.pmf b = 1 / 2 := by
    intro b
    have : Q0hat.fst = Q0.fst := by
      refine probDist_ext fun b' => ?_
      change ∑ xh : Fin 3, (Q0.map (fun bu => (bu.1, g (bu.2, 0)))).pmf (b', xh) = Q0.fst.pmf b'
      unfold ProbDist.map ProbDist.fst; dsimp only
      rw [Finset.sum_comm]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b']
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single (g (u, 0))]
        · simp
        · intro xh _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b'' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this]; exact hQ0_B b
  -- Sub-distribution `Q1` on `Bool × Bool × Fin kU` conditioned on `S = 1`.
  let Q1 : ProbDist (Bool × Bool × Fin kU) :=
    { pmf := fun byu => 2 * Q.pmf (mkX true byu.1, mkY1 byu.2.1, byu.2.2)
      nonneg := fun byu => mul_nonneg (by norm_num) (Q.nonneg _)
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, hQ_xy]
        simp [Fintype.sum_bool, mkX, mkY1, srcP, srcPmf]; ring }
  have hQ1_marg : Q1.map (fun t => (t.1, t.2.1)) = bscP0Joint := by
    refine probDist_ext fun ⟨b, y'⟩ => ?_
    unfold ProbDist.map Q1; dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single y']
      · simp only [↓reduceIte, ← Finset.mul_sum, hQ_xy]
        cases b <;> cases y' <;> simp [mkX, mkY1, srcP, srcPmf, bscP0Joint] <;> ring
      · intro y'' _ hy''; exact Finset.sum_eq_zero fun _ _ => by simp [hy'']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b' _ hb'; rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Markovity of `Q1` follows directly from Markovity of `Q`.
  have hQ1_markov : condMutualInfo (Q1.map (fun t => (t.2.2, t.2.1, t.1))) = 0 := by
    set RQ := Q.map (fun t => (t.2.2, t.2.1, t.1))
    set R1 := Q1.map (fun t => (t.2.2, t.2.1, t.1))
    have hciQ := (condMutualInfo_eq_zero_iff RQ).mp hmarkov
    rw [condMutualInfo_eq_zero_iff]
    have hRQ_pmf : ∀ u y x, RQ.pmf (u, y, x) = Q.pmf (x, y, u) := by
      intro u y x
      let e : (Fin 4 × Fin 3 × Fin kU) ≃ (Fin kU × Fin 3 × Fin 4) :=
        { toFun := fun t => (t.2.2, t.2.1, t.1)
          invFun := fun t => (t.2.2, t.2.1, t.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      change (Q.map e).pmf (u, y, x) = _
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (e.symm (u, y, x))]
      · simp [e]
      · intro a _ hne
        have : e a ≠ (u, y, x) := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR1_pmf : ∀ u y' b, R1.pmf (u, y', b) = Q1.pmf (b, y', u) := by
      intro u y' b
      let e : (Bool × Bool × Fin kU) ≃ (Fin kU × Bool × Bool) :=
        { toFun := fun t => (t.2.2, t.2.1, t.1)
          invFun := fun t => (t.2.2, t.2.1, t.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      change (Q1.map e).pmf (u, y', b) = _
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (e.symm (u, y', b))]
      · simp [e]
      · intro a _ hne
        have : e a ≠ (u, y', b) := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hRQ_z : ∀ b : Bool, (RQ.map (fun t => t.2.2)).pmf (mkX true b) = 1 / 4 := by
      intro b
      rw [InfoTheory.Known.map_z_pmf]
      simp_rw [hRQ_pmf]
      rw [Finset.sum_comm]
      simp_rw [hQ_xy]
      cases b <;> simp [Fin.sum_univ_three, mkX, srcP, srcPmf] <;> ring
    have hRQ_xz : ∀ u b, (RQ.map (fun t => (t.1, t.2.2))).pmf (u, mkX true b) =
        (1 / 2 : ℝ) * (R1.map (fun t => (t.1, t.2.2))).pmf (u, b) := by
      intro u b
      rw [InfoTheory.Known.map_xz_pmf, InfoTheory.Known.map_xz_pmf]
      simp_rw [hRQ_pmf, hR1_pmf, Q1]
      rw [Fin.sum_univ_three, Fintype.sum_bool]
      have h0 : Q.pmf (mkX true b, 0, u) = 0 := hQ_supp _ _ _ (by cases b <;> simp [mkX, srcP, srcPmf])
      rw [h0]; simp [mkY1]; ring
    have hRQ_yz : ∀ y' b, (RQ.map (fun t => (t.2.1, t.2.2))).pmf (mkY1 y', mkX true b) =
        (1 / 2 : ℝ) * (R1.map (fun t => (t.2.1, t.2.2))).pmf (y', b) := by
      intro y' b
      rw [InfoTheory.Known.map_yz_pmf, InfoTheory.Known.map_yz_pmf]
      simp_rw [hRQ_pmf, hR1_pmf, Q1]
      rw [← Finset.mul_sum]; ring
    have hR1_z : ∀ b, (R1.map (fun t => t.2.2)).pmf b = 1 / 2 := by
      intro b
      rw [InfoTheory.Known.map_z_pmf]
      simp_rw [hR1_pmf, Q1]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hQ_xy]
      cases b <;> simp [Fintype.sum_bool, mkX, mkY1, srcP, srcPmf] <;> ring
    refine probDist_ext fun ⟨u, y', b⟩ => ?_
    change R1.pmf (u, y', b) = if (R1.map (fun t => t.2.2)).pmf b = 0 then 0 else
      (R1.map (fun t => (t.1, t.2.2))).pmf (u, b) *
      (R1.map (fun t => (t.2.1, t.2.2))).pmf (y', b) /
      (R1.map (fun t => t.2.2)).pmf b
    have hval := congrArg (fun D : ProbDist (Fin kU × Fin 3 × Fin 4) => D.pmf (u, mkY1 y', mkX true b)) hciQ
    change RQ.pmf (u, mkY1 y', mkX true b) = if (RQ.map (fun t => t.2.2)).pmf (mkX true b) = 0 then 0 else
      (RQ.map (fun t => (t.1, t.2.2))).pmf (u, mkX true b) *
      (RQ.map (fun t => (t.2.1, t.2.2))).pmf (mkY1 y', mkX true b) /
      (RQ.map (fun t => t.2.2)).pmf (mkX true b) at hval
    rw [hRQ_pmf, hRQ_z, hRQ_xz, hRQ_yz] at hval
    rw [hR1_pmf, hR1_z]
    change 2 * Q.pmf (mkX true b, mkY1 y', u) = _
    rw [hval]
    have h14 : ¬ ((1 : ℝ) / 4 = 0) := by norm_num
    have h12 : ¬ ((1 : ℝ) / 2 = 0) := by norm_num
    rw [ite_eq_right h14, ite_eq_right h12]
    ring
  -- Key identity: `I(X; U | Y) = (1/2) I(B; U | S=0) + (1/2) I(B; U | Y', S=1)`.
  have hcmi_split : condMutualInfo (Q.map (fun t => (t.1, t.2.2, t.2.1))) =
      (1 / 2 : ℝ) * mutualInfo Q0 +
      (1 / 2 : ℝ) * condMutualInfo (Q1.map (fun t => (t.1, t.2.2, t.2.1))) := by
    -- Compute each of the 4 Shannon entropies in `condMutualInfo` by splitting over `y = 0` vs `y ∈ {1, 2}`!
    set R := Q.map (fun t => (t.1, t.2.2, t.2.1))
    set R1 := Q1.map (fun t => (t.1, t.2.2, t.2.1))
    have hR_pmf : ∀ x u y, R.pmf (x, u, y) = Q.pmf (x, y, u) := by
      intro x u y
      let e : (Fin 4 × Fin 3 × Fin kU) ≃ (Fin 4 × Fin kU × Fin 3) :=
        { toFun := fun t => (t.1, t.2.2, t.2.1)
          invFun := fun t => (t.1, t.2.2, t.2.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      change (Q.map e).pmf (x, u, y) = _
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (e.symm (x, u, y))]
      · simp [e]
      · intro a _ hne
        have : e a ≠ (x, u, y) := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR1_pmf : ∀ b u y', R1.pmf (b, u, y') = Q1.pmf (b, y', u) := by
      intro b u y'
      let e : (Bool × Bool × Fin kU) ≃ (Bool × Fin kU × Bool) :=
        { toFun := fun t => (t.1, t.2.2, t.2.1)
          invFun := fun t => (t.1, t.2.2, t.2.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      change (Q1.map e).pmf (b, u, y') = _
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (e.symm (b, u, y'))]
      · simp [e]
      · intro a _ hne
        have : e a ≠ (b, u, y') := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hhalf_neg : ∀ p : ℝ, 0 ≤ p → negPLogP ((1 / 2 : ℝ) * p) = (1 / 2 : ℝ) * negPLogP p + (1 / 2 : ℝ) * p := by
      intro p hp
      rw [negPLogP_mul_nonneg' (by norm_num) hp]
      have h12 : negPLogP (1 / 2 : ℝ) = 1 / 2 := by
        unfold negPLogP; rw [ite_eq_right (by norm_num), one_div, log2_inv, log2_two]; ring
      rw [h12]; ring
    -- 1. `H(X, U, Y) = 1 + (1/2) H(Q0) + (1/2) H(R1)`
    have hH_XUY : shannonEntropy R = 1 + (1 / 2 : ℝ) * shannonEntropy Q0 + (1 / 2 : ℝ) * shannonEntropy R1 := by
      have hQ0_ent : shannonEntropy Q0 =
          (∑ u : Fin kU, negPLogP (2 * Q.pmf (1, 0, u))) + (∑ u : Fin kU, negPLogP (2 * Q.pmf (0, 0, u))) := by
        unfold shannonEntropy; rw [Fintype.sum_prod_type, Fintype.sum_bool]; rfl
      have hR1_ent : shannonEntropy R1 =
          (∑ u : Fin kU, (negPLogP (2 * Q.pmf (3, 2, u)) + negPLogP (2 * Q.pmf (3, 1, u)))) +
          (∑ u : Fin kU, (negPLogP (2 * Q.pmf (2, 2, u)) + negPLogP (2 * Q.pmf (2, 1, u)))) := by
        unfold shannonEntropy; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, hR1_pmf, Fintype.sum_bool]; rfl
      rw [hQ0_ent, hR1_ent]
      unfold shannonEntropy
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hR_pmf, Fin.sum_univ_four, Fin.sum_univ_three]
      have h00 : ∀ u, Q.pmf (0, 1, u) = 0 := fun u => hQ_supp 0 1 u (by simp [srcP, srcPmf])
      have h01 : ∀ u, Q.pmf (0, 2, u) = 0 := fun u => hQ_supp 0 2 u (by simp [srcP, srcPmf])
      have h10 : ∀ u, Q.pmf (1, 1, u) = 0 := fun u => hQ_supp 1 1 u (by simp [srcP, srcPmf])
      have h11 : ∀ u, Q.pmf (1, 2, u) = 0 := fun u => hQ_supp 1 2 u (by simp [srcP, srcPmf])
      have h20 : ∀ u, Q.pmf (2, 0, u) = 0 := fun u => hQ_supp 2 0 u (by simp [srcP, srcPmf])
      have h30 : ∀ u, Q.pmf (3, 0, u) = 0 := fun u => hQ_supp 3 0 u (by simp [srcP, srcPmf])
      simp only [h00, h01, h10, h11, h20, h30, negPLogP_zero, add_zero, zero_add]
      have hrewrite : ∀ x y u, negPLogP (Q.pmf (x, y, u)) =
          (1 / 2 : ℝ) * negPLogP (2 * Q.pmf (x, y, u)) + Q.pmf (x, y, u) := by
        intro x y u
        have h := hhalf_neg (2 * Q.pmf (x, y, u)) (mul_nonneg (by norm_num) (Q.nonneg _))
        have h1 : (1 / 2 : ℝ) * (2 * Q.pmf (x, y, u)) = Q.pmf (x, y, u) := by ring
        rw [h1] at h; linarith
      simp_rw [hrewrite, Finset.sum_add_distrib, ← Finset.mul_sum, hQ_xy]
      simp [srcP, srcPmf, Finset.sum_add_distrib]
      ring
    -- 2. `H(X, Y) = 1 + (1/2) H(Q0.fst) + (1/2) H(R1.map (fun t => (t.1, t.2.2)))`
    have hH_XY : shannonEntropy (R.map (fun t => (t.1, t.2.2))) =
        1 + (1 / 2 : ℝ) * shannonEntropy Q0.fst +
        (1 / 2 : ℝ) * shannonEntropy (R1.map (fun t => (t.1, t.2.2))) := by
      have h1 : R.map (fun t => (t.1, t.2.2)) = srcP := by
        rw [← hmarg]; dsimp [R]; rw [map_comp_eq]; rfl
      have h2 : R1.map (fun t => (t.1, t.2.2)) = bscP0Joint := by
        rw [← hQ1_marg]; dsimp [R1]; rw [map_comp_eq]; rfl
      rw [h1, h2]
      unfold shannonEntropy
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp [Fin.sum_univ_four, Fin.sum_univ_three, srcP, srcPmf, bscP0Joint, hQ0_B, negPLogP_zero]
      have h14 : negPLogP (4⁻¹ : ℝ) = (1 / 2 : ℝ) * negPLogP (2⁻¹ : ℝ) + 1 / 4 := by
        have := hhalf_neg (1 / 2) (by norm_num); norm_num at this ⊢; linarith
      have hp4 : negPLogP (p0 / 4) = (1 / 2 : ℝ) * negPLogP (p0 / 2) + p0 / 4 := by
        have := hhalf_neg (p0 / 2) (by linarith [p0_pos]); ring_nf at this ⊢; linarith
      have h1p4 : negPLogP ((1 - p0) / 4) = (1 / 2 : ℝ) * negPLogP ((1 - p0) / 2) + (1 - p0) / 4 := by
        have := hhalf_neg ((1 - p0) / 2) (by linarith [p0_lt_half]); ring_nf at this ⊢; linarith
      rw [h14, hp4, h1p4]; ring
    -- 3. `H(U, Y) = 1 + (1/2) H(Q0.snd) + (1/2) H(R1.map (fun t => (t.2.1, t.2.2)))`
    have hH_UY : shannonEntropy (R.map (fun t => (t.2.1, t.2.2))) =
        1 + (1 / 2 : ℝ) * shannonEntropy Q0.snd +
        (1 / 2 : ℝ) * shannonEntropy (R1.map (fun t => (t.2.1, t.2.2))) := by
      have hR_uy : ∀ u y, (R.map (fun t => (t.2.1, t.2.2))).pmf (u, y) = ∑ x : Fin 4, Q.pmf (x, y, u) := by
        intro u y; rw [InfoTheory.Known.map_yz_pmf]; simp_rw [hR_pmf]
      have hR1_uy : ∀ u y', (R1.map (fun t => (t.2.1, t.2.2))).pmf (u, y') = ∑ b : Bool, Q1.pmf (b, y', u) := by
        intro u y'; rw [InfoTheory.Known.map_yz_pmf]; simp_rw [hR1_pmf]
      have h0_eq : ∀ u, (R.map (fun t => (t.2.1, t.2.2))).pmf (u, 0) = (1 / 2 : ℝ) * Q0.snd.pmf u := by
        intro u; rw [hR_uy]; simp only [Fin.sum_univ_four]
        have h20 : Q.pmf (2, 0, u) = 0 := hQ_supp 2 0 u (by simp [srcP, srcPmf])
        have h30 : Q.pmf (3, 0, u) = 0 := hQ_supp 3 0 u (by simp [srcP, srcPmf])
        rw [h20, h30]; change _ = (1 / 2 : ℝ) * ∑ b : Bool, 2 * Q.pmf (mkX false b, 0, u)
        simp [Fintype.sum_bool, mkX]; ring
      have h1_eq : ∀ u y', (R.map (fun t => (t.2.1, t.2.2))).pmf (u, mkY1 y') =
          (1 / 2 : ℝ) * (R1.map (fun t => (t.2.1, t.2.2))).pmf (u, y') := by
        intro u y'; rw [hR_uy, hR1_uy]; simp only [Fin.sum_univ_four, Fintype.sum_bool, Q1]
        have h0y : Q.pmf (0, mkY1 y', u) = 0 := hQ_supp 0 _ u (by cases y' <;> simp [mkY1, srcP, srcPmf])
        have h1y : Q.pmf (1, mkY1 y', u) = 0 := hQ_supp 1 _ u (by cases y' <;> simp [mkY1, srcP, srcPmf])
        rw [h0y, h1y]; simp [mkX]; ring
      unfold shannonEntropy
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_three, Fintype.sum_bool]
      have hsum_q0 : ∑ u : Fin kU, Q0.snd.pmf u = 1 := Q0.snd.sum_one
      have hsum_r1 : ∑ u : Fin kU, ((R1.map (fun t => (t.2.1, t.2.2))).pmf (u, true) +
          (R1.map (fun t => (t.2.1, t.2.2))).pmf (u, false)) = 1 := by
        have := (R1.map (fun t => (t.2.1, t.2.2))).sum_one
        rw [Fintype.sum_prod_type] at this
        simpa [Fintype.sum_bool] using this
      have hterm : ∀ u : Fin kU,
          negPLogP ((R.map (fun t => (t.2.1, t.2.2))).pmf (u, 0)) +
          negPLogP ((R.map (fun t => (t.2.1, t.2.2))).pmf (u, 1)) +
          negPLogP ((R.map (fun t => (t.2.1, t.2.2))).pmf (u, 2)) =
          (1 / 2 : ℝ) * negPLogP (Q0.snd.pmf u) + (1 / 2 : ℝ) * Q0.snd.pmf u +
          (1 / 2 : ℝ) * (negPLogP ((R1.map (fun t => (t.2.1, t.2.2))).pmf (u, true)) +
            negPLogP ((R1.map (fun t => (t.2.1, t.2.2))).pmf (u, false))) +
          (1 / 2 : ℝ) * ((R1.map (fun t => (t.2.1, t.2.2))).pmf (u, true) +
            (R1.map (fun t => (t.2.1, t.2.2))).pmf (u, false)) := by
        intro u
        have h1' : (1 : Fin 3) = mkY1 false := rfl
        have h2' : (2 : Fin 3) = mkY1 true := rfl
        rw [h0_eq u, h1', h1_eq u false, h2', h1_eq u true,
          hhalf_neg _ (Q0.snd.nonneg u),
          hhalf_neg _ ((R1.map (fun t => (t.2.1, t.2.2))).nonneg (u, false)),
          hhalf_neg _ ((R1.map (fun t => (t.2.1, t.2.2))).nonneg (u, true))]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        hsum_q0, hsum_r1]
      ring
    -- 4. `H(Y) = 1 + (1/2) * 0 + (1/2) H(Y' | S=1)`
    have hH_Y : shannonEntropy (R.map (fun t => t.2.2)) =
        1 + (1 / 2 : ℝ) * shannonEntropy (R1.map (fun t => t.2.2)) := by
      have hRy : ∀ y : Fin 3, (R.map (fun t => t.2.2)).pmf y = if y = 0 then 1 / 2 else 1 / 4 := by
        intro y
        rw [InfoTheory.Known.map_z_pmf]
        simp_rw [hR_pmf]
        have : ∑ x : Fin 4, ∑ u : Fin kU, Q.pmf (x, y, u) = ∑ x : Fin 4, srcP.pmf (x, y) :=
          Finset.sum_congr rfl fun x _ => hQ_xy x y
        rw [this]
        fin_cases y <;> simp [Fin.sum_univ_four, srcP, srcPmf] <;> ring
      have hR1y : ∀ y' : Bool, (R1.map (fun t => t.2.2)).pmf y' = 1 / 2 := by
        intro y'
        rw [InfoTheory.Known.map_z_pmf]
        simp_rw [hR1_pmf, Q1]
        have : ∑ b : Bool, ∑ u : Fin kU, 2 * Q.pmf (mkX true b, mkY1 y', u) =
            ∑ b : Bool, 2 * srcP.pmf (mkX true b, mkY1 y') :=
          Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum, hQ_xy]
        rw [this]
        cases y' <;> simp [Fintype.sum_bool, mkX, mkY1, srcP, srcPmf] <;> ring
      unfold shannonEntropy
      rw [Fin.sum_univ_three, Fintype.sum_bool, hRy 0, hRy 1, hRy 2, hR1y true, hR1y false]
      have h10 : ¬ ((1 : Fin 3) = 0) := by decide
      have h20 : ¬ ((2 : Fin 3) = 0) := by decide
      simp only [↓reduceIte, h10, h20]
      have h12 : negPLogP (1 / 2 : ℝ) = 1 / 2 := by
        unfold negPLogP; rw [ite_eq_right (by norm_num), one_div, log2_inv, log2_two]; ring
      have h14 : negPLogP (1 / 4 : ℝ) = 1 / 2 := by
        have := hhalf_neg (1 / 2) (by norm_num); rw [h12] at this; norm_num at this ⊢; linarith
      rw [h12, h14]; ring
    unfold condMutualInfo mutualInfo
    dsimp only
    rw [hH_XY, hH_UY, hH_XUY, hH_Y]
    ring
  -- Data processing on `S = 0`: `mutualInfo Q0hat ≤ mutualInfo Q0`.
  have hdpi : mutualInfo Q0hat ≤ mutualInfo Q0 := by
    have h1 : shannonEntropy Q0hat.fst = shannonEntropy Q0.fst := by
      unfold shannonEntropy; simp [hQ0hat_B, hQ0_B]
    -- `I(B; g(U,0)) = H(B) - H(B | g(U,0)) ≤ H(B) - H(B | U) = I(B; U)` via `condMutualInfo_nonneg`!
    -- Specifically, consider triple `(B, U, g(U, 0))` under `Q0`: `I(B; U | g(U,0)) ≥ 0`!
    let T : ProbDist (Bool × Fin kU × Fin 3) := Q0.map (fun bu => (bu.1, bu.2, g (bu.2, 0)))
    have hT_nonneg : 0 ≤ condMutualInfo T := condMutualInfo_nonneg T
    have hT_all : shannonEntropy T = shannonEntropy Q0 := by
      refine le_antisymm (shannonEntropy_map_le _ Q0) ?_
      have hback : T.map (fun t => (t.1, t.2.1)) = Q0 := by
        dsimp [T]; rw [map_comp_eq]
        refine probDist_ext fun bu => ?_
        unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single bu]
        · simp
        · intro a _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc shannonEntropy Q0 = shannonEntropy (T.map (fun t => (t.1, t.2.1))) := by rw [hback]
        _ ≤ shannonEntropy T := shannonEntropy_map_le _ T
    have hT_xz : T.map (fun t => (t.1, t.2.2)) = Q0hat := by
      dsimp [T, Q0hat]; rw [map_comp_eq]; rfl
    have hT_yz : shannonEntropy (T.map (fun t => (t.2.1, t.2.2))) = shannonEntropy Q0.snd := by
      have h1 : T.map (fun t => (t.2.1, t.2.2)) = Q0.snd.map (fun u => (u, g (u, 0))) := by
        dsimp [T]; rw [map_comp_eq]
        refine probDist_ext fun ⟨u, xh⟩ => ?_
        unfold ProbDist.map ProbDist.snd; dsimp only
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun u' _ => ?_
        by_cases h : (u', g (u', 0)) = (u, xh)
        · simp [h]
        · simp [h]
      rw [h1]
      refine le_antisymm (shannonEntropy_map_le _ Q0.snd) ?_
      have hback : (Q0.snd.map (fun u => (u, g (u, 0)))).map Prod.fst = Q0.snd := by
        rw [map_comp_eq]
        refine probDist_ext fun u => ?_
        unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single u]
        · simp
        · intro u' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc shannonEntropy Q0.snd = shannonEntropy ((Q0.snd.map (fun u => (u, g (u, 0)))).map Prod.fst) := by
            rw [hback]
        _ ≤ shannonEntropy (Q0.snd.map (fun u => (u, g (u, 0)))) := shannonEntropy_map_le _ _
    have hT_z : T.map (fun t => t.2.2) = Q0hat.snd := by
      dsimp [T, Q0hat]; rw [map_comp_eq]
      refine probDist_ext fun xh => ?_
      unfold ProbDist.map ProbDist.snd; dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ⟨b, u⟩ _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold condMutualInfo at hT_nonneg
    dsimp only at hT_nonneg
    rw [hT_xz, hT_yz, hT_all, hT_z] at hT_nonneg
    unfold mutualInfo
    linarith
  -- Apply Claim 1 to `Q0hat` and Claim 2 to `Q1`, and combine with distortion splitting!
  have hc1 := claim1_lower Q0hat hQ0hat_B
  have hc2 := claim2_lower Q1 hQ1_marg hQ1_markov (fun uy' => g (uy'.1, mkY1 uy'.2))
  -- Split expected distortion into `S = 0` and `S = 1`.
  have hdist_split :
      (∑ t : Fin 4 × Fin 3 × Fin kU, Q.pmf t * srcD.dist t.1 (g (t.2.2, t.2.1))) =
      (1 / 2 : ℝ) * (w0 * ∑ bx : Bool × Fin 3, Q0hat.pmf bx * d0Unscaled bx.1 bx.2) +
      (1 / 2 : ℝ) * (C0 + ∑ t : Bool × Bool × Fin kU, Q1.pmf t * d1Unscaled t.1 (g (t.2.2, mkY1 t.2.1))) := by
    have h0_dist : ∑ bx : Bool × Fin 3, Q0hat.pmf bx * d0Unscaled bx.1 bx.2 =
        ∑ bu : Bool × Fin kU, Q0.pmf bu * d0Unscaled bu.1 (g (bu.2, 0)) := by
      unfold Q0hat ProbDist.map; dsimp only
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun bu _ => ?_
      rw [Finset.sum_eq_single (bu.1, g (bu.2, 0))]
      · simp
      · intro bx _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0_dist]
    have hQ1_sum1 : C0 = ∑ t : Bool × Bool × Fin kU, Q1.pmf t * C0 := by
      rw [← Finset.sum_mul, Q1.sum_one, one_mul]
    rw [hQ1_sum1, ← Finset.sum_add_distrib]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three]
    have h00 : ∀ u, Q.pmf (0, 1, u) = 0 := fun u => hQ_supp 0 1 u (by simp [srcP, srcPmf])
    have h01 : ∀ u, Q.pmf (0, 2, u) = 0 := fun u => hQ_supp 0 2 u (by simp [srcP, srcPmf])
    have h10 : ∀ u, Q.pmf (1, 1, u) = 0 := fun u => hQ_supp 1 1 u (by simp [srcP, srcPmf])
    have h11 : ∀ u, Q.pmf (1, 2, u) = 0 := fun u => hQ_supp 1 2 u (by simp [srcP, srcPmf])
    have h20 : ∀ u, Q.pmf (2, 0, u) = 0 := fun u => hQ_supp 2 0 u (by simp [srcP, srcPmf])
    have h30 : ∀ u, Q.pmf (3, 0, u) = 0 := fun u => hQ_supp 3 0 u (by simp [srcP, srcPmf])
    simp only [h00, h01, h10, h11, h20, h30, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    simp_rw [Fintype.sum_bool]
    simp [Q0, Q1, srcD, srcDistFun, xS, xB, mkX, mkY1, mul_add, add_mul, Finset.mul_sum, Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin kU))) rfl fun u _ => ?_
    ring
  have hlam_w0 : lam1 * w0 = lamStar := by unfold w0; field_simp [lam1_pos.ne']
  have hrwz := rwz_identity
  set S0 := ∑ bx : Bool × Fin 3, Q0hat.pmf bx * d0Unscaled bx.1 bx.2
  set S1 := ∑ t : Bool × Bool × Fin kU, Q1.pmf t * d1Unscaled t.1 (g (t.2.2, mkY1 t.2.1))
  have hdist' : lam1 * ((1 / 2 : ℝ) * (w0 * S0) + (1 / 2 : ℝ) * (C0 + S1)) ≤ lam1 * D0 := by
    rw [← hdist_split]; exact mul_le_mul_of_nonneg_left hdist lam1_pos.le
  have hdist'' : (1 / 2 : ℝ) * (lamStar * S0) + (1 / 2 : ℝ) * (lam1 * (C0 + S1)) ≤ lam1 * D0 := by
    calc (1 / 2 : ℝ) * (lamStar * S0) + (1 / 2 : ℝ) * (lam1 * (C0 + S1))
        = lam1 * ((1 / 2 : ℝ) * (w0 * S0) + (1 / 2 : ℝ) * (C0 + S1)) := by
            rw [← hlam_w0]; ring
      _ ≤ lam1 * D0 := hdist'
  rw [hcmi_split]
  linarith

/-- Matching single-letter upper bound: `wynerZivRate srcP srcD D0 ≤ lamStar / 8`. -/
private lemma src_wynerZivRate_le : wynerZivRate srcP srcD D0 ≤ lamStar / 8 := by
  -- Use `kU = 3` (`0 ↔ false`, `1 ↔ true`, `2 ↔ e`).
  -- On `S = 0`: mix `U = 2` with probability `α = (3/4 - d0Minus) / (1 - d0Minus)` and
  -- `U = B ⊕ W` (`W ~ Bern(p0Minus)`) with probability `1 - α`; set `g(u, 0) = u`.
  -- On `S = 1`: set `U = 2` deterministically and `g(u, y) = if y = 2 then 1 else 0` (i.e. `Y'`).
  let α : ℝ := (3 / 4 - d0Minus) / (1 - d0Minus)
  have h1md : 0 < 1 - d0Minus := by linarith [d0Minus_lt_three_fifths]
  have hα0 : 0 < α := div_pos (by linarith [d0Minus_lt_three_fifths]) h1md
  have hα1 : α < 1 := by
    rw [div_lt_one h1md]; linarith
  let pU0 : Bool → Fin 3 → ℝ := fun b u =>
    match b, u.val with
    | false, 0 => (1 - α) * (1 - p0Minus)
    | false, 1 => (1 - α) * p0Minus
    | true, 0 => (1 - α) * p0Minus
    | true, 1 => (1 - α) * (1 - p0Minus)
    | _, _ => α
  have hpU0_nonneg : ∀ b u, 0 ≤ pU0 b u := fun b u => by
    cases b <;> fin_cases u <;> simp only [pU0] <;>
      nlinarith [hα0, hα1, p0Minus_pos, p0Minus_lt_half]
  have hpU0_sum : ∀ b, ∑ u : Fin 3, pU0 b u = 1 := fun b => by
    cases b <;> simp [Fin.sum_univ_three, pU0] <;> ring
  let Q : ProbDist (Fin 4 × Fin 3 × Fin 3) :=
    { pmf := fun t =>
        if xS t.1 = false then srcP.pmf (t.1, t.2.1) * pU0 (xB t.1) t.2.2
        else if t.2.2 = 2 then srcP.pmf (t.1, t.2.1) else 0
      nonneg := fun t => by
        split_ifs
        · exact mul_nonneg (srcP.nonneg _) (hpU0_nonneg _ _)
        · exact srcP.nonneg _
        · exact le_rfl
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        trans (∑ x : Fin 4, ∑ y : Fin 3, srcP.pmf (x, y))
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases hs : xS x = false
          · simp only [hs, ↓reduceIte, ← Finset.mul_sum, hpU0_sum, mul_one]
          · simp only [hs, ↓reduceIte, Fin.sum_univ_three]; simp
        · rw [← Fintype.sum_prod_type]; exact srcP.sum_one }
  let g : Fin 3 × Fin 3 → Fin 3 := fun uy =>
    if uy.2 = 0 then uy.1 else if uy.2 = 2 then 1 else 0
  have hmarg : Q.map (fun t => (t.1, t.2.1)) = srcP := by
    refine probDist_ext fun ⟨x, y⟩ => ?_
    unfold ProbDist.map Q; dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
      · simp only [↓reduceIte]
        by_cases hs : xS x = false
        · simp only [hs, ↓reduceIte, ← Finset.mul_sum, hpU0_sum, mul_one]
        · simp only [hs, ↓reduceIte, Fin.sum_univ_three]; simp
      · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hx'; rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmarkov : condMutualInfo (Q.map (fun t => (t.2.2, t.2.1, t.1))) = 0 := by
    rw [condMutualInfo_eq_zero_iff]
    set R := Q.map (fun t => (t.2.2, t.2.1, t.1))
    have hR_pmf : ∀ u y x, R.pmf (u, y, x) = Q.pmf (x, y, u) := by
      intro u y x
      let e : (Fin 4 × Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3 × Fin 4) :=
        { toFun := fun t => (t.2.2, t.2.1, t.1)
          invFun := fun t => (t.2.2, t.2.1, t.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      change (Q.map e).pmf (u, y, x) = _
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (e.symm (u, y, x))]
      · simp [e]
      · intro a _ hne
        have : e a ≠ (u, y, x) := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR_z : ∀ x, (R.map (fun t => t.2.2)).pmf x = 1 / 4 := by
      intro x
      rw [InfoTheory.Known.map_z_pmf]
      simp_rw [hR_pmf]
      fin_cases x <;> simp [Fin.sum_univ_three, Q, xS, xB, srcP, srcPmf, pU0] <;> ring
    have hR_yz : ∀ y x, (R.map (fun t => (t.2.1, t.2.2))).pmf (y, x) = srcP.pmf (x, y) := by
      intro y x
      rw [InfoTheory.Known.map_yz_pmf]
      simp_rw [hR_pmf]
      dsimp only [Q]
      by_cases hs : xS x = false
      · simp only [hs, ↓reduceIte, ← Finset.mul_sum, hpU0_sum, mul_one]
      · simp only [hs, ↓reduceIte, Fin.sum_univ_three]; simp
    have hR_xz : ∀ u x, (R.map (fun t => (t.1, t.2.2))).pmf (u, x) =
        if xS x = false then (1 / 4 : ℝ) * pU0 (xB x) u else if u = 2 then 1 / 4 else 0 := by
      intro u x
      rw [InfoTheory.Known.map_xz_pmf]
      simp_rw [hR_pmf]
      fin_cases x <;> fin_cases u <;> simp [Fin.sum_univ_three, Q, xS, xB, srcP, srcPmf, pU0] <;> ring
    refine probDist_ext fun ⟨u, y, x⟩ => ?_
    change R.pmf (u, y, x) = if (R.map (fun t => t.2.2)).pmf x = 0 then 0 else
      (R.map (fun t => (t.1, t.2.2))).pmf (u, x) *
      (R.map (fun t => (t.2.1, t.2.2))).pmf (y, x) /
      (R.map (fun t => t.2.2)).pmf x
    rw [hR_pmf, hR_z, hR_xz, hR_yz]
    dsimp only [Q]
    have h14 : ¬ ((1 : ℝ) / 4 = 0) := by norm_num
    rw [ite_eq_right h14]
    by_cases hs : xS x = false
    · simp only [hs, ↓reduceIte]; ring
    · simp only [hs, ↓reduceIte]
      by_cases hu : u = 2 <;> simp [hu] <;> ring
  have hdist : (∑ t : Fin 4 × Fin 3 × Fin 3, Q.pmf t * srcD.dist t.1 (g (t.2.2, t.2.1))) ≤ D0 := by
    have heq : (∑ t : Fin 4 × Fin 3 × Fin 3, Q.pmf t * srcD.dist t.1 (g (t.2.2, t.2.1))) = D0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_four, Fin.sum_univ_three, Q, srcP, srcPmf, srcD, srcDistFun,
        g, xS, xB, pU0, d0Unscaled, d1Unscaled]
      have hα_val : (1 - α) * (3 * p0Minus) + α = 3 / 4 := by
        dsimp [α]
        have h1md' : 1 - 3 * p0Minus ≠ 0 := by unfold d0Minus at h1md; linarith
        unfold d0Minus
        field_simp [h1md']
        ring
      have hw : w0 * ((1 - α) * (3 * p0Minus) + α) = 3 / 4 * w0 := by rw [hα_val]; ring
      unfold D0
      linarith
    exact heq.le
  -- Compute `condMutualInfo (Q.map (fun t => (t.1, t.2.2, t.2.1))) = lamStar / 8`.
  have hcmi : condMutualInfo (Q.map (fun t => (t.1, t.2.2, t.2.1))) = lamStar / 8 := by
    set R := Q.map (fun t => (t.1, t.2.2, t.2.1))
    have hR_pmf : ∀ x u y, R.pmf (x, u, y) = Q.pmf (x, y, u) := by
      intro x u y
      let e : (Fin 4 × Fin 3 × Fin 3) ≃ (Fin 4 × Fin 3 × Fin 3) :=
        { toFun := fun t => (t.1, t.2.2, t.2.1)
          invFun := fun t => (t.1, t.2.2, t.2.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      change (Q.map e).pmf (x, u, y) = _
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (e.symm (x, u, y))]
      · simp [e]
      · intro a _ hne
        have : e a ≠ (x, u, y) := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR_xz : ∀ x y, (R.map (fun t => (t.1, t.2.2))).pmf (x, y) = srcP.pmf (x, y) := by
      intro x y
      have : R.map (fun t => (t.1, t.2.2)) = srcP := by rw [← hmarg]; dsimp [R]; rw [map_comp_eq]; rfl
      rw [this]
    have hR_yz : ∀ u y, (R.map (fun t => (t.2.1, t.2.2))).pmf (u, y) =
        match u.val, y.val with
        | 0, 0 => (1 - α) / 4
        | 1, 0 => (1 - α) / 4
        | 2, 0 => α / 2
        | 2, 1 => 1 / 4
        | 2, 2 => 1 / 4
        | _, _ => 0 := by
      intro u y
      rw [InfoTheory.Known.map_yz_pmf]
      simp_rw [hR_pmf]
      fin_cases u <;> fin_cases y <;> simp [Fin.sum_univ_four, Q, xS, xB, srcP, srcPmf, pU0] <;> ring
    have hR_z : ∀ y, (R.map (fun t => t.2.2)).pmf y = if y = 0 then 1 / 2 else 1 / 4 := by
      intro y
      rw [InfoTheory.Known.map_z_pmf]
      simp_rw [hR_pmf]
      fin_cases y <;> simp [Fin.sum_univ_four, Fin.sum_univ_three, Q, xS, xB, srcP, srcPmf, pU0] <;> ring
    unfold condMutualInfo shannonEntropy
    dsimp only
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hR_pmf, hR_xz, hR_yz, hR_z]
    simp [Fin.sum_univ_four, Fin.sum_univ_three, Q, srcP, srcPmf, xS, xB, pU0, negPLogP_zero]
    have h_a : (4⁻¹ : ℝ) * ((1 - α) * (1 - p0Minus)) = ((1 - α) / 4) * (1 - p0Minus) := by ring
    have h_b : (4⁻¹ : ℝ) * ((1 - α) * p0Minus) = ((1 - α) / 4) * p0Minus := by ring
    have h_c : (4⁻¹ : ℝ) * α = (1 / 2 : ℝ) * (α / 2) := by ring
    rw [h_a, h_b, h_c,
      negPLogP_mul_nonneg' (by linarith [hα1]) (by linarith [p0Minus_lt_half]),
      negPLogP_mul_nonneg' (by linarith [hα1]) p0Minus_pos.le,
      negPLogP_mul_nonneg' (by norm_num) (by linarith [hα0])]
    have h12 : negPLogP (1 / 2 : ℝ) = 1 / 2 := by
      unfold negPLogP; rw [ite_eq_right (by norm_num), one_div, log2_inv, log2_two]; ring
    have h12' : negPLogP (2⁻¹ : ℝ) = 1 / 2 := by simpa [one_div] using h12
    have h14 : negPLogP (4⁻¹ : ℝ) = 1 / 2 := by
      rw [show (4⁻¹ : ℝ) = (1 / 2) * (1 / 2) by norm_num,
        negPLogP_mul_nonneg' (by norm_num) (by norm_num), h12]; ring
    rw [h12, h12', h14]
    have hr0 : negPLogP p0Minus + negPLogP (1 - p0Minus) = 1 - lamStar * (1 - d0Minus) := by
      have := r0Minus_eq; unfold r0Minus binaryEntropy at this; linarith
    have h1ma : 1 - α = (1 / 4 : ℝ) / (1 - d0Minus) := by
      dsimp [α]; field_simp [h1md.ne']; ring
    have hgoal : (1 - α) * (1 - (negPLogP p0Minus + negPLogP (1 - p0Minus))) / 2 = lamStar / 8 := by
      rw [hr0, h1ma]; field_simp [h1md.ne']; ring
    linarith
  calc wynerZivRate srcP srcD D0
      ≤ condMutualInfo (Q.map (fun t => (t.1, t.2.2, t.2.1))) :=
        InfoTheory.Known.Certificates.NonAsymptoticLossyDispersion.wynerZivRate_le_of_admissible
          srcP srcD Q g (by norm_num) hmarg hmarkov hdist
    _ = lamStar / 8 := hcmi

private theorem src_wynerZivRate_eq : wynerZivRate srcP srcD D0 = lamStar / 8 :=
  le_antisymm src_wynerZivRate_le src_wynerZivRate_ge

private theorem src_isInterior : IsInteriorDistortion srcP srcD D0 := by
  refine ⟨?_, ?_⟩
  · rw [src_wynerZivRate_eq]; linarith [lamStar_gt_half]
  · let Qwit : ProbDist (Fin 4 × Fin 3 × Fin 2) :=
      { pmf := fun t => if t.2.2 = (if xB t.1 then 1 else 0) then srcP.pmf (t.1, t.2.1) else 0
        nonneg := fun t => by by_cases h : t.2.2 = (if xB t.1 then 1 else 0) <;> simp [h, srcP.nonneg]
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
          trans (∑ x : Fin 4, ∑ y : Fin 3, srcP.pmf (x, y))
          · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            cases xB x <;> simp
          · rw [← Fintype.sum_prod_type]; exact srcP.sum_one }
    let gwit : Fin 2 × Fin 3 → Fin 3 := fun uy => if uy.1 = 1 then 1 else 0
    refine ⟨2, Qwit, gwit, by norm_num, ?_, ?_, ?_⟩
    · refine probDist_ext fun ⟨x, y⟩ => ?_
      unfold ProbDist.map Qwit; dsimp only
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
        · simp only [↓reduceIte, Fin.sum_univ_two]; cases xB x <;> simp
        · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [hy']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hx'; rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [condMutualInfo_eq_zero_iff]
      set R := Qwit.map (fun t => (t.2.2, t.2.1, t.1))
      have hR_pmf : ∀ u y x, R.pmf (u, y, x) = Qwit.pmf (x, y, u) := by
        intro u y x
        let e : (Fin 4 × Fin 3 × Fin 2) ≃ (Fin 2 × Fin 3 × Fin 4) :=
          { toFun := fun t => (t.2.2, t.2.1, t.1)
            invFun := fun t => (t.2.2, t.2.1, t.1)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        change (Qwit.map e).pmf (u, y, x) = _
        unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single (e.symm (u, y, x))]
        · simp [e]
        · intro a _ hne
          have : e a ≠ (u, y, x) := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR_z : ∀ x, (R.map (fun t => t.2.2)).pmf x = 1 / 4 := by
        intro x; rw [InfoTheory.Known.map_z_pmf]; simp_rw [hR_pmf]
        fin_cases x <;> simp [Fin.sum_univ_three, Qwit, xB, srcP, srcPmf] <;> ring
      have hR_xz : ∀ u x, (R.map (fun t => (t.1, t.2.2))).pmf (u, x) =
          if u = (if xB x then 1 else 0) then 1 / 4 else 0 := by
        intro u x; rw [InfoTheory.Known.map_xz_pmf]; simp_rw [hR_pmf]
        fin_cases x <;> fin_cases u <;> simp [Fin.sum_univ_three, Qwit, xB, srcP, srcPmf] <;> ring
      have hR_yz : ∀ y x, (R.map (fun t => (t.2.1, t.2.2))).pmf (y, x) = srcP.pmf (x, y) := by
        intro y x; rw [InfoTheory.Known.map_yz_pmf]; simp_rw [hR_pmf]
        rw [Fin.sum_univ_two]; dsimp only [Qwit]; cases xB x <;> simp
      refine probDist_ext fun ⟨u, y, x⟩ => ?_
      change R.pmf (u, y, x) = if (R.map (fun t => t.2.2)).pmf x = 0 then 0 else
        (R.map (fun t => (t.1, t.2.2))).pmf (u, x) *
        (R.map (fun t => (t.2.1, t.2.2))).pmf (y, x) /
        (R.map (fun t => t.2.2)).pmf x
      rw [hR_pmf, hR_z, hR_xz, hR_yz]; dsimp only [Qwit]
      have h14 : ¬ ((1 : ℝ) / 4 = 0) := by norm_num
      rw [ite_eq_right h14]
      by_cases h : u = (if xB x then 1 else 0) <;> simp [h] <;> ring
    · have hdist : (∑ t : Fin 4 × Fin 3 × Fin 2, Qwit.pmf t * srcD.dist t.1 (gwit (t.2.2, t.2.1))) = C0 / 2 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        simp [Fin.sum_univ_four, Fin.sum_univ_three, Qwit, srcP, srcPmf, srcD,
          srcDistFun, gwit, xS, xB, d0Unscaled, d1Unscaled]
        ring
      rw [hdist]; unfold D0; linarith [w0_pos, p0_pos]

end CounterexampleSource

/-! ### Section 5: Elementary Combinatorial, Sphere-Covering, Binning, and Moment Lemmas -/

section CombinatoricsAndMoments

/-- Elementary identity `(n + 1) * C(n, k) = (k + 1) * C(n + 1, k + 1)`. -/
private lemma succ_mul_choose_eq' (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  have h := Nat.choose_succ_right_eq (n + 1) k
  -- `C(n+1, k+1) * (k+1) = C(n+1, k) * (n + 1 - k)` — even simpler, use `Nat.succ_mul_choose_eq` via `Nat.add_one_mul_choose_eq` or factorial:
  by_cases hk : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hk
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hk)
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub, Nat.factorial_succ n, Nat.factorial_succ k] at h2
    have hpos : 0 < k.factorial * (n - k).factorial :=
      Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
    have h3 : ((n + 1) * Nat.choose n k) * (k.factorial * (n - k).factorial) =
        ((k + 1) * Nat.choose (n + 1) (k + 1)) * (k.factorial * (n - k).factorial) := by
      calc ((n + 1) * Nat.choose n k) * (k.factorial * (n - k).factorial)
          = (n + 1) * (Nat.choose n k * k.factorial * (n - k).factorial) := by ring
        _ = (n + 1) * n.factorial := by rw [h1]
        _ = Nat.choose (n + 1) (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := h2.symm
        _ = ((k + 1) * Nat.choose (n + 1) (k + 1)) * (k.factorial * (n - k).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos h3
  · have hk1 : n < k := by omega
    have hk2 : n + 1 < k + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hk1, Nat.choose_eq_zero_of_lt hk2, mul_zero, mul_zero]

/-- Elementary Wallis-product induction: `(C(2m, m) / 2^(2m))² ≤ 1 / (2m + 1)`. -/
private lemma even_central_binom_sq (m : ℕ) :
    ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hchoose_nat : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
        2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      have h1 := succ_mul_choose_eq' (2 * m + 1) m
      have h2 := succ_mul_choose_eq' (2 * m) m
      have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
        congr 1; omega
      rw [hsymm] at h2
      have h4 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h4]
      have h5 : (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) =
          (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by
        calc (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1))
            = (m + 1) * ((2 * m + 2) * Nat.choose (2 * m + 1) m) := by rw [← h1]
          _ = 2 * (m + 1) * ((m + 1) * Nat.choose (2 * m + 1) m) := by ring
          _ = 2 * (m + 1) * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [← h2]
          _ = (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h5
    have hchoose : ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (2 : ℝ) ^ (2 * (m + 1))) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
      have hcast : ((m : ℝ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
        exact_mod_cast hchoose_nat
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2m2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
      have hpow : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
      rw [hpow]
      have h2p : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
      field_simp [hm1, h2m2, h2p]
      nlinarith
    rw [hchoose, mul_pow]
    have hstep : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / (2 * (m : ℝ) + 1)) ≤
        1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have h1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
      have h3 : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 1 := by positivity
      rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) h3]
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) hstep

/-- Elementary central-binomial upper bound: `C(n, k) / 2^n ≤ 1 / √n` for all `n ≥ 1`. -/
private lemma central_binom_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (Nat.choose n k : ℝ) / (2 : ℝ) ^ n ≤ 1 / Real.sqrt (n : ℝ) := by
  have hmid : (Nat.choose n k : ℝ) ≤ (Nat.choose n (n / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle k n
  refine le_trans (div_le_div_of_nonneg_right hmid (by positivity)) ?_
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m, show 2 * m / 2 = m by omega]
    have hsq := even_central_binom_sq m
    have hle : ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 ≤ 1 / (2 * (m : ℝ)) := by
      refine le_trans hsq ?_
      have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by
        have : 1 ≤ 2 * m := by omega
        exact_mod_cast (by omega : 0 < 2 * m)
      exact one_div_le_one_div_of_le hm_pos (by linarith)
    have hnn : 0 ≤ (Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m) := by positivity
    have hsqrt := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq hnn, Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hsqrt
  · rw [show (2 * m + 1) / 2 = m by omega]
    have hrel_nat : (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
      have h2 := succ_mul_choose_eq' (2 * m) m
      have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]; congr 1; omega
      rw [hsymm] at h2; exact h2.symm
    have hrel : (Nat.choose (2 * m + 1) m : ℝ) / (2 : ℝ) ^ (2 * m + 1) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
      have hcast : ((m : ℝ) + 1) * (Nat.choose (2 * m + 1) m : ℝ) =
          (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hrel_nat
      rw [pow_succ]
      have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
      field_simp [h1, h2, h3]
      nlinarith
    have hfrac : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hle1 : (Nat.choose (2 * m + 1) m : ℝ) / (2 : ℝ) ^ (2 * m + 1) ≤
        (Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m) := by
      rw [hrel]
      exact mul_le_of_le_one_left (by positivity) hfrac
    have hsqrt := Real.sqrt_le_sqrt (even_central_binom_sq m)
    rw [Real.sqrt_sq (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt
    refine le_trans hle1 ?_
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hsqrt

/-- Exact identity `q^r * (1 - q)^(K - r) = 2^(-(K * h₂(q)))` when `q = r / K` and `0 < r < K`. -/
private lemma rpow_neg_binaryEntropy_eq {K r : ℕ} (hr0 : 0 < r) (hrK : r < K) :
    ((r : ℝ) / K) ^ r * (1 - (r : ℝ) / K) ^ (K - r) =
      (2 : ℝ) ^ (-((K : ℝ) * binaryEntropy ((r : ℝ) / K))) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 < (r : ℝ) / K := div_pos (Nat.cast_pos.mpr hr0) hKpos
  have hq1 : (r : ℝ) / K < 1 := (div_lt_one hKpos).mpr (Nat.cast_lt.mpr hrK)
  have h1mq : 0 < 1 - (r : ℝ) / K := by linarith
  have hlhs_pos : 0 < ((r : ℝ) / K) ^ r * (1 - (r : ℝ) / K) ^ (K - r) :=
    mul_pos (pow_pos hq0 r) (pow_pos h1mq (K - r))
  rw [← two_rpow_log2 hlhs_pos]
  congr 1
  rw [log2_mul_pos (pow_pos hq0 r) (pow_pos h1mq (K - r)), log2_pow, log2_pow]
  unfold binaryEntropy negPLogP
  rw [ite_eq_right (not_le.mpr hq0), ite_eq_right (not_le.mpr h1mq)]
  have hsub : ((K - r : ℕ) : ℝ) = (K : ℝ) - (r : ℝ) := Nat.cast_sub hrK.le
  rw [hsub]
  field_simp [hKpos.ne']
  ring

/-- Standard binomial lower bound `2^(K * h₂(r / K)) / (K + 1) ≤ C(K, r)` for `1 ≤ K`, `r ≤ K`. -/
private lemma binom_ge_h2 {K r : ℕ} (hK : 1 ≤ K) (hr : r ≤ K) :
    (2 : ℝ) ^ ((K : ℝ) * binaryEntropy ((r : ℝ) / K)) / ((K : ℝ) + 1) ≤ (Nat.choose K r : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp [binaryEntropy, negPLogP, log2]
    exact inv_le_one_of_one_le₀ (by linarith)
  rcases hr.eq_or_lt with rfl | hrK
  · rw [div_self hKpos.ne']
    simp [binaryEntropy, negPLogP, log2]
    exact inv_le_one_of_one_le₀ (by linarith)
  set q : ℝ := (r : ℝ) / K
  have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr hr0) hKpos
  have hq1 : q < 1 := (div_lt_one hKpos).mpr (Nat.cast_lt.mpr hrK)
  let term : ℕ → ℝ := fun j => (Nat.choose K j : ℝ) * q ^ j * (1 - q) ^ (K - j)
  have hstep : ∀ j < K, (j + 1 : ℝ) * (1 - q) * term (j + 1) = (K - j : ℝ) * q * term j := by
    intro j hj
    dsimp [term]
    have hchoose : ((j + 1 : ℕ) : ℝ) * (Nat.choose K (j + 1) : ℝ) =
        ((K - j : ℕ) : ℝ) * (Nat.choose K j : ℝ) := by
      have hnat : Nat.choose K (j + 1) * (j + 1) = Nat.choose K j * (K - j) := by
        have := Nat.choose_succ_right_eq K j
        linarith
      exact_mod_cast (by linarith : (j + 1) * Nat.choose K (j + 1) = (K - j) * Nat.choose K j)
    have hKsub : K - j = (K - (j + 1)) + 1 := by omega
    rw [hKsub, pow_succ (1 - q), pow_succ q]
    have hcast1 : ((K - j : ℕ) : ℝ) = (K : ℝ) - (j : ℝ) := Nat.cast_sub hj.le
    rw [hcast1] at hchoose
    push_cast at hchoose
    calc ((j : ℝ) + 1) * (1 - q) * ((Nat.choose K (j + 1) : ℝ) * (q ^ j * q) * (1 - q) ^ (K - (j + 1)))
        = (((j : ℝ) + 1) * (Nat.choose K (j + 1) : ℝ)) * q ^ j * q * ((1 - q) ^ (K - (j + 1)) * (1 - q)) := by ring
      _ = (((K : ℝ) - (j : ℝ)) * (Nat.choose K j : ℝ)) * q ^ j * q * ((1 - q) ^ (K - (j + 1)) * (1 - q)) := by
            rw [hchoose]
      _ = ((K : ℝ) - (j : ℝ)) * q * ((Nat.choose K j : ℝ) * q ^ j * ((1 - q) ^ (K - (j + 1)) * (1 - q))) := by ring
  have hinc : ∀ j < r, term j ≤ term (j + 1) := by
    intro j hj
    have hs := hstep j (lt_trans hj hrK)
    have hpos_den : 0 < ((j : ℝ) + 1) * (1 - q) := mul_pos (by positivity) (by linarith)
    have hle : ((j : ℝ) + 1) * (1 - q) ≤ ((K : ℝ) - (j : ℝ)) * q := by
      dsimp [q]; rw [mul_div_assoc', le_div_iff₀ hKpos]
      have h1 : (1 - (r : ℝ) / K) * K = (K : ℝ) - (r : ℝ) := by field_simp [hKpos.ne']
      have hjr : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hj
      nlinarith
    have hterm_nn : 0 ≤ term j := by dsimp [term]; positivity
    nlinarith
  have hdec : ∀ j, r ≤ j → j < K → term (j + 1) ≤ term j := by
    intro j hge hj
    have hs := hstep j hj
    have hpos_den : 0 < ((j : ℝ) + 1) * (1 - q) := mul_pos (by positivity) (by linarith)
    have hle : ((K : ℝ) - (j : ℝ)) * q ≤ ((j : ℝ) + 1) * (1 - q) := by
      dsimp [q]; rw [mul_div_assoc', div_le_iff₀ hKpos]
      have h1 : (1 - (r : ℝ) / K) * K = (K : ℝ) - (r : ℝ) := by field_simp [hKpos.ne']
      have hrj : (r : ℝ) ≤ (j : ℝ) := by exact_mod_cast hge
      nlinarith
    have hterm_nn : 0 ≤ term j := by dsimp [term]; positivity
    nlinarith
  have hmax : ∀ j ≤ K, term j ≤ term r := by
    have hinc_chain : ∀ d a, a + d ≤ r → term a ≤ term (a + d) := by
      intro d
      induction d with
      | zero => intro a _; simp
      | succ d ih =>
        intro a hle
        exact le_trans (ih a (by omega)) (hinc (a + d) (by omega))
    have hdec_chain : ∀ d, r + d ≤ K → term (r + d) ≤ term r := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle
        exact le_trans (hdec (r + d) (by omega) (by omega)) (ih (by omega))
    intro j hj
    by_cases h : j ≤ r
    · have := hinc_chain (r - j) j (by omega)
      rwa [show j + (r - j) = r by omega] at this
    · have := hdec_chain (j - r) (by omega)
      rwa [show r + (j - r) = j by omega] at this
  have hsum_one : ∑ j ∈ Finset.range (K + 1), term j = 1 := by
    have hbin := add_pow q (1 - q) K
    rw [add_sub_cancel, one_pow] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]; ring
  have hsum_le : (1 : ℝ) ≤ ((K : ℝ) + 1) * term r := by
    calc (1 : ℝ) = ∑ j ∈ Finset.range (K + 1), term j := hsum_one.symm
      _ ≤ ∑ _j ∈ Finset.range (K + 1), term r :=
          Finset.sum_le_sum fun j hj => hmax j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((K : ℝ) + 1) * term r := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hterm_r : term r = (Nat.choose K r : ℝ) * (2 : ℝ) ^ (-((K : ℝ) * binaryEntropy q)) := by
    dsimp [term]; rw [mul_assoc, rpow_neg_binaryEntropy_eq hr0 hrK]
  rw [hterm_r] at hsum_le
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((K : ℝ) * binaryEntropy q) := Real.rpow_pos_of_pos (by norm_num) _
  have hinv : (2 : ℝ) ^ (-((K : ℝ) * binaryEntropy q)) * (2 : ℝ) ^ ((K : ℝ) * binaryEntropy q) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
  have hmul := mul_le_mul_of_nonneg_right hsum_le hpow_pos.le
  calc (2 : ℝ) ^ ((K : ℝ) * binaryEntropy q)
      = 1 * (2 : ℝ) ^ ((K : ℝ) * binaryEntropy q) := (one_mul _).symm
    _ ≤ ((K : ℝ) + 1) * ((Nat.choose K r : ℝ) * (2 : ℝ) ^ (-((K : ℝ) * binaryEntropy q))) *
          (2 : ℝ) ^ ((K : ℝ) * binaryEntropy q) := hmul
    _ = (Nat.choose K r : ℝ) * ((K : ℝ) + 1) *
          ((2 : ℝ) ^ (-((K : ℝ) * binaryEntropy q)) * (2 : ℝ) ^ ((K : ℝ) * binaryEntropy q)) := by ring
    _ = (Nat.choose K r : ℝ) * ((K : ℝ) + 1) := by rw [hinv, mul_one]

/-- Standard Hamming-ball volume upper bound: for `2t ≤ N`,
    `∑_{j ≤ t} C(N, j) ≤ 2^(N * h₂(t / N))`. -/
private lemma hamming_ball_le_h2 {N t : ℕ} (hN : 1 ≤ N) (ht : 2 * t ≤ N) :
    (∑ j ∈ Finset.range (t + 1), (Nat.choose N j : ℝ)) ≤
      (2 : ℝ) ^ ((N : ℝ) * binaryEntropy ((t : ℝ) / N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · simp [binaryEntropy, negPLogP, log2]
  have htN : t < N := by omega
  set q : ℝ := (t : ℝ) / N
  have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr ht0) hNpos
  have hq_half : q ≤ 1 / 2 := by
    dsimp [q]; rw [div_le_iff₀ hNpos]
    have : (2 : ℝ) * (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast ht
    linarith
  have h1mq : 0 < 1 - q := by linarith
  have hq_le_1mq : q ≤ 1 - q := by linarith
  have hmono_pow : ∀ j ≤ t, q ^ t * (1 - q) ^ (N - t) ≤ q ^ j * (1 - q) ^ (N - j) := by
    intro j hj
    have h1 : t = j + (t - j) := by omega
    have h2 : N - j = (N - t) + (t - j) := by omega
    have hpow : q ^ (t - j) ≤ (1 - q) ^ (t - j) := pow_le_pow_left₀ hq0.le hq_le_1mq _
    calc q ^ t * (1 - q) ^ (N - t)
        = q ^ (j + (t - j)) * (1 - q) ^ (N - t) := by rw [← h1]
      _ = (q ^ j * (1 - q) ^ (N - t)) * q ^ (t - j) := by rw [pow_add]; ring
      _ ≤ (q ^ j * (1 - q) ^ (N - t)) * (1 - q) ^ (t - j) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = q ^ j * (1 - q) ^ ((N - t) + (t - j)) := by rw [pow_add]; ring
      _ = q ^ j * (1 - q) ^ (N - j) := by rw [← h2]
  have hsum : (q ^ t * (1 - q) ^ (N - t)) * (∑ j ∈ Finset.range (t + 1), (Nat.choose N j : ℝ)) ≤ 1 := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range (t + 1), (q ^ t * (1 - q) ^ (N - t)) * (Nat.choose N j : ℝ)
        ≤ ∑ j ∈ Finset.range (t + 1), (q ^ j * (1 - q) ^ (N - j)) * (Nat.choose N j : ℝ) :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_right (hmono_pow j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (N + 1), (q ^ j * (1 - q) ^ (N - j)) * (Nat.choose N j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun j _ _ => by positivity)
      _ = (q + (1 - q)) ^ N := by rw [add_pow]
      _ = 1 := by rw [add_sub_cancel, one_pow]
  rw [rpow_neg_binaryEntropy_eq ht0 htN] at hsum
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((N : ℝ) * binaryEntropy q) := Real.rpow_pos_of_pos (by norm_num) _
  have hinv : (2 : ℝ) ^ ((N : ℝ) * binaryEntropy q) * (2 : ℝ) ^ (-((N : ℝ) * binaryEntropy q)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_left hsum hpow_pos.le
  calc ∑ j ∈ Finset.range (t + 1), (Nat.choose N j : ℝ)
      = 1 * ∑ j ∈ Finset.range (t + 1), (Nat.choose N j : ℝ) := (one_mul _).symm
    _ = ((2 : ℝ) ^ ((N : ℝ) * binaryEntropy q) * (2 : ℝ) ^ (-((N : ℝ) * binaryEntropy q))) *
          ∑ j ∈ Finset.range (t + 1), (Nat.choose N j : ℝ) := by rw [hinv]
    _ = (2 : ℝ) ^ ((N : ℝ) * binaryEntropy q) *
          ((2 : ℝ) ^ (-((N : ℝ) * binaryEntropy q)) * ∑ j ∈ Finset.range (t + 1), (Nat.choose N j : ℝ)) := by ring
    _ ≤ (2 : ℝ) ^ ((N : ℝ) * binaryEntropy q) * 1 := hmul
    _ = (2 : ℝ) ^ ((N : ℝ) * binaryEntropy q) := mul_one _

/-- Cardinality of the Hamming sphere `{c : Fin K → Bool | hammingDist c b = r}` equals `C(K, r)`. -/
private lemma card_hammingSphere (K r : ℕ) (b : Fin K → Bool) :
    ((Finset.univ.filter (fun c : Fin K → Bool => hammingDist c b = r)).card : ℝ) =
      (Nat.choose K r : ℝ) := by
  classical
  suffices hnat : (Finset.univ.filter (fun c : Fin K → Bool => hammingDist c b = r)).card =
      Nat.choose K r by exact_mod_cast hnat
  have hcard_ps : (Finset.powersetCard r (Finset.univ : Finset (Fin K))).card = Nat.choose K r := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_ps]
  refine Finset.card_bij (fun c _ => Finset.univ.filter (fun i => c i ≠ b i)) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hc⟩
  · intro c₁ _ c₂ _ heq
    funext i
    have hi : i ∈ Finset.univ.filter (fun i => c₁ i ≠ b i) ↔
        i ∈ Finset.univ.filter (fun i => c₂ i ≠ b i) := by rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases hc1 : c₁ i <;> cases hc2 : c₂ i <;> cases hb : b i <;> simp_all
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    refine ⟨fun i => if i ∈ s then !(b i) else b i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (Finset.univ.filter (fun i => (if i ∈ s then !(b i) else b i) ≠ b i)).card = r
      have hset : Finset.univ.filter (fun i => (if i ∈ s then !(b i) else b i) ≠ b i) = s := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ s <;> simp [hi]
      rw [hset, hs.2]
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ s <;> simp [hi]

/-- Cardinality of the Hamming ball `{c : Fin N → Bool | hammingDist c b ≤ t}` equals
    `∑_{j ≤ t} C(N, j)`. -/
private lemma card_hammingBall (N t : ℕ) (b : Fin N → Bool) :
    ((Finset.univ.filter (fun c : Fin N → Bool => hammingDist c b ≤ t)).card : ℝ) =
      ∑ j ∈ Finset.range (t + 1), (Nat.choose N j : ℝ) := by
  classical
  have hpart : Finset.univ.filter (fun c : Fin N → Bool => hammingDist c b ≤ t) =
      (Finset.range (t + 1)).biUnion (fun j => Finset.univ.filter (fun c => hammingDist c b = j)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun h => ⟨hammingDist c b, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨j, hj, heq⟩ => heq ▸ Nat.lt_succ_iff.mp hj⟩
  rw [hpart, Finset.card_biUnion]
  · push_cast
    exact Finset.sum_congr rfl fun j _ => card_hammingSphere N j b
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
    exact hne (hc1.symm.trans hc2)

/-- Pigeonhole principle for finite expectations: if `E_W[f] < B`, then `∃ ω, f ω < B`. -/
private lemma exists_lt_of_expectation_lt {Ω : Type*} [Fintype Ω] (W : ProbDist Ω)
    (f : Ω → ℝ) {B : ℝ} (h : ∑ ω : Ω, W.pmf ω * f ω < B) :
    ∃ ω : Ω, f ω < B := by
  by_contra hall
  push Not at hall
  have hge : B ≤ ∑ ω : Ω, W.pmf ω * f ω := by
    calc B = ∑ ω : Ω, W.pmf ω * B := by rw [← Finset.sum_mul, W.sum_one, one_mul]
      _ ≤ ∑ ω : Ω, W.pmf ω * f ω :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hall ω) (W.nonneg ω)
  linarith

/-- Pigeonhole principle for finite expectations: if `E_W[f] ≤ B`, then `∃ ω, f ω ≤ B`. -/
private lemma exists_le_of_expectation_le {Ω : Type*} [Fintype Ω] (W : ProbDist Ω)
    (f : Ω → ℝ) {B : ℝ} (h : ∑ ω : Ω, W.pmf ω * f ω ≤ B) :
    ∃ ω : Ω, f ω ≤ B := by
  by_contra hall
  push Not at hall
  have hex : ∃ ω₀ : Ω, 0 < W.pmf ω₀ := by
    by_contra hnone; push Not at hnone
    have h0 : ∑ ω : Ω, W.pmf ω = 0 :=
      Finset.sum_eq_zero fun ω _ => le_antisymm (hnone ω) (W.nonneg ω)
    linarith [W.sum_one]
  obtain ⟨ω₀, hω₀⟩ := hex
  have hlt : B < ∑ ω : Ω, W.pmf ω * f ω := by
    have hB : B = ∑ ω : Ω, W.pmf ω * B := by rw [← Finset.sum_mul, W.sum_one, one_mul]
    rw [hB]
    exact Finset.sum_lt_sum
      (fun ω _ => mul_le_mul_of_nonneg_left (hall ω).le (W.nonneg ω))
      ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (hall ω₀) hω₀⟩
  linarith

/-- **Exact-Radius Sphere Covering Lemma:** If `2^K * exp(-L * C(K, r) / 2^K) < 1`, there exists
    a deterministic codebook of `L` codewords in `Fin K → Bool` covering every `b : Fin K → Bool`
    at exact Hamming distance `r`. -/
private lemma exact_radius_sphere_covering {K r L : ℕ}
    (hcov : (2 : ℝ) ^ K * Real.exp (-((L : ℝ) * (Nat.choose K r : ℝ) / (2 : ℝ) ^ K)) < 1) :
    ∃ (codebook : Fin L → (Fin K → Bool)) (enc : (Fin K → Bool) → Fin L),
      ∀ b : Fin K → Bool, hammingDist (codebook (enc b)) b = r := by
  classical
  let U : ProbDist (Fin K → Bool) := ProbDist.uniform
  let W : ProbDist (Fin L → (Fin K → Bool)) := iidDist U L
  let uncov : (Fin L → (Fin K → Bool)) → ℝ := fun C =>
    ∑ b : Fin K → Bool, if ∀ m : Fin L, hammingDist (C m) b ≠ r then (1 : ℝ) else 0
  have hcard : (Fintype.card (Fin K → Bool) : ℝ) = (2 : ℝ) ^ K := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hU_pmf : ∀ c : Fin K → Bool, U.pmf c = 1 / (2 : ℝ) ^ K := fun _ => by
    simp [U, ProbDist.uniform, hcard]
  have hexp : ∑ C : Fin L → (Fin K → Bool), W.pmf C * uncov C ≤
      (2 : ℝ) ^ K * Real.exp (-((L : ℝ) * (Nat.choose K r : ℝ) / (2 : ℝ) ^ K)) := by
    simp_rw [uncov, Finset.mul_sum]
    rw [Finset.sum_comm]
    have heach : ∀ b : Fin K → Bool,
        ∑ C : Fin L → (Fin K → Bool), W.pmf C *
          (if ∀ m : Fin L, hammingDist (C m) b ≠ r then (1 : ℝ) else 0) ≤
        Real.exp (-((L : ℝ) * (Nat.choose K r : ℝ) / (2 : ℝ) ^ K)) := by
      intro b
      have hprod_ind : ∀ C : Fin L → (Fin K → Bool),
          W.pmf C * (if ∀ m : Fin L, hammingDist (C m) b ≠ r then (1 : ℝ) else 0) =
          ∏ m : Fin L, U.pmf (C m) * (if hammingDist (C m) b ≠ r then (1 : ℝ) else 0) := by
        intro C
        change (∏ m : Fin L, U.pmf (C m)) * _ = _
        rw [Finset.prod_mul_distrib]
        congr 1
        by_cases hall : ∀ m : Fin L, hammingDist (C m) b ≠ r
        · rw [if_pos hall]
          exact (Finset.prod_eq_one fun m _ => if_pos (hall m)).symm
        · rw [if_neg hall]
          push Not at hall
          obtain ⟨m₀, hm₀⟩ := hall
          exact (Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [hm₀])).symm
      simp_rw [hprod_ind]
      rw [← Fintype.prod_sum (fun (_ : Fin L) (c : Fin K → Bool) =>
        U.pmf c * if hammingDist c b ≠ r then (1 : ℝ) else 0)]
      have hsingle : ∑ c : Fin K → Bool, U.pmf c * (if hammingDist c b ≠ r then (1 : ℝ) else 0) =
          1 - (Nat.choose K r : ℝ) / (2 : ℝ) ^ K := by
        have h1 : ∑ c : Fin K → Bool, U.pmf c * (if hammingDist c b ≠ r then (1 : ℝ) else 0) +
            ∑ c : Fin K → Bool, U.pmf c * (if hammingDist c b = r then (1 : ℝ) else 0) = 1 := by
          trans (∑ c : Fin K → Bool, U.pmf c)
          · rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            by_cases h : hammingDist c b = r <;> simp [h]
          · exact U.sum_one
        have h2 : ∑ c : Fin K → Bool, U.pmf c * (if hammingDist c b = r then (1 : ℝ) else 0) =
            (Nat.choose K r : ℝ) / (2 : ℝ) ^ K := by
          have hrew : ∀ c : Fin K → Bool,
              U.pmf c * (if hammingDist c b = r then (1 : ℝ) else 0) =
              if hammingDist c b = r then (1 / (2 : ℝ) ^ K) else 0 := fun c => by
            rw [hU_pmf]; split_ifs <;> ring
          simp_rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_hammingSphere]
          ring
        linarith
      simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h1m_nn : 0 ≤ 1 - (Nat.choose K r : ℝ) / (2 : ℝ) ^ K := by
        rw [← hsingle]
        exact Finset.sum_nonneg fun c _ => by split_ifs <;> [exact mul_nonneg (U.nonneg c) zero_le_one; exact mul_nonneg (U.nonneg c) le_rfl]
      calc (1 - (Nat.choose K r : ℝ) / (2 : ℝ) ^ K) ^ L
          ≤ (Real.exp (-((Nat.choose K r : ℝ) / (2 : ℝ) ^ K))) ^ L :=
            pow_le_pow_left₀ h1m_nn (by linarith [Real.add_one_le_exp (-((Nat.choose K r : ℝ) / (2 : ℝ) ^ K))]) L
        _ = Real.exp (-((L : ℝ) * (Nat.choose K r : ℝ) / (2 : ℝ) ^ K)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    calc ∑ b : Fin K → Bool, ∑ C : Fin L → (Fin K → Bool),
            W.pmf C * (if ∀ m : Fin L, hammingDist (C m) b ≠ r then (1 : ℝ) else 0)
        ≤ ∑ _b : Fin K → Bool, Real.exp (-((L : ℝ) * (Nat.choose K r : ℝ) / (2 : ℝ) ^ K)) :=
          Finset.sum_le_sum fun b _ => heach b
      _ = (2 : ℝ) ^ K * Real.exp (-((L : ℝ) * (Nat.choose K r : ℝ) / (2 : ℝ) ^ K)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  obtain ⟨C, hC⟩ := exists_lt_of_expectation_lt W uncov (lt_of_le_of_lt hexp hcov)
  have hcover : ∀ b : Fin K → Bool, ∃ m : Fin L, hammingDist (C m) b = r := by
    intro b
    by_contra hnone
    push Not at hnone
    have hge1 : (1 : ℝ) ≤ uncov C := by
      have hterm : (if ∀ m : Fin L, hammingDist (C m) b ≠ r then (1 : ℝ) else 0) = 1 := if_pos hnone
      rw [← hterm]
      exact Finset.single_le_sum
        (f := fun b' : Fin K → Bool => if ∀ m : Fin L, hammingDist (C m) b' ≠ r then (1 : ℝ) else 0)
        (fun b' _ => by split_ifs <;> norm_num) (Finset.mem_univ b)
    linarith
  exact ⟨C, fun b => Classical.choose (hcover b), fun b => Classical.choose_spec (hcover b)⟩

/-- Product distribution of `N` independent `Bern(q i)` random variables on `Fin N → Bool`. -/
private noncomputable def bernProdDist {N : ℕ} (q : Fin N → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) : ProbDist (Fin N → Bool) :=
  piProdDist fun i => ProbDist.bernoulli (q i) (hq0 i) (hq1 i)

/-- **Moments of centered independent Bernoulli sums** (by induction on `N`):
    for `S(x) = ∑ i, ((if x i then 1 else 0) - q i)` under `bernProdDist q`:
    - `E[S] = 0`,
    - `E[S²] = ∑ i, q i * (1 - q i)`,
    - if `∀ i, 1 / 6 ≤ q i * (1 - q i)`, then `E[S⁴] ≤ 3 * (E[S²])²`. -/
private lemma bernProdDist_moments :
    ∀ (N : ℕ) (q : Fin N → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1),
      let P := bernProdDist q hq0 hq1
      let S : (Fin N → Bool) → ℝ := fun x => ∑ i : Fin N, ((if x i then (1 : ℝ) else 0) - q i)
      let V : ℝ := ∑ i : Fin N, q i * (1 - q i)
      (∑ x, P.pmf x * S x = 0) ∧
      (∑ x, P.pmf x * (S x) ^ 2 = V) ∧
      ((∀ i, 1 / 6 ≤ q i * (1 - q i)) → ∑ x, P.pmf x * (S x) ^ 4 ≤ 3 * V ^ 2)
  | 0, q, hq0, hq1 => by
      simp [bernProdDist, piProdDist]
  | N + 1, q, hq0, hq1 => by
      dsimp only
      let q' : Fin N → ℝ := fun i => q i.succ
      have hq'0 : ∀ i, 0 ≤ q' i := fun i => hq0 i.succ
      have hq'1 : ∀ i, q' i ≤ 1 := fun i => hq1 i.succ
      obtain ⟨hE1, hE2, hE4⟩ := bernProdDist_moments N q' hq'0 hq'1
      dsimp only at hE1 hE2 hE4
      let P := bernProdDist q hq0 hq1
      let P' := bernProdDist q' hq'0 hq'1
      let P0 := ProbDist.bernoulli (q 0) (hq0 0) (hq1 0)
      let S : (Fin (N + 1) → Bool) → ℝ := fun x => ∑ i : Fin (N + 1), ((if x i then (1 : ℝ) else 0) - q i)
      let S' : (Fin N → Bool) → ℝ := fun x => ∑ i : Fin N, ((if x i then (1 : ℝ) else 0) - q' i)
      let X0 : Bool → ℝ := fun b => (if b then (1 : ℝ) else 0) - q 0
      let V' : ℝ := ∑ i : Fin N, q' i * (1 - q' i)
      let v0 : ℝ := q 0 * (1 - q 0)
      let e : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun x => (x 0, fun i => x i.succ)
          left_inv := fun ⟨_, _⟩ => by ext <;> simp
          right_inv := fun x => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      have hsplit : ∀ f : (Fin (N + 1) → Bool) → ℝ,
          ∑ x : Fin (N + 1) → Bool, P.pmf x * f x =
          ∑ b : Bool, ∑ y : Fin N → Bool, P0.pmf b * P'.pmf y * f (Fin.cons b y) := by
        intro f
        rw [← Fintype.sum_equiv e (fun p => P.pmf (e p) * f (e p)) (fun x => P.pmf x * f x) (fun _ => rfl),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
        have hpmf : P.pmf (Fin.cons b y) = P0.pmf b * P'.pmf y := by
          change (∏ i : Fin (N + 1), (ProbDist.bernoulli (q i) (hq0 i) (hq1 i)).pmf
            (Fin.cons (α := fun _ => Bool) b y i)) = _
          rw [Fin.prod_univ_succ]; rfl
        rw [show e (b, y) = Fin.cons b y from rfl, hpmf]
      have hS_cons : ∀ b y, S (Fin.cons b y) = X0 b + S' y := fun b y => by
        dsimp [S, X0, S', q']; rw [Fin.sum_univ_succ]; simp
      have hX1 : ∑ b : Bool, P0.pmf b * X0 b = 0 := by
        rw [Fintype.sum_bool]; simp [P0, ProbDist.bernoulli, X0]; ring
      have hX2 : ∑ b : Bool, P0.pmf b * (X0 b) ^ 2 = v0 := by
        rw [Fintype.sum_bool]; simp [P0, ProbDist.bernoulli, X0, v0]; ring
      have hX4 : ∑ b : Bool, P0.pmf b * (X0 b) ^ 4 = v0 * (1 - 3 * v0) := by
        rw [Fintype.sum_bool]; simp [P0, ProbDist.bernoulli, X0, v0]; ring
      have hfact : ∀ (f : Bool → ℝ) (g : (Fin N → Bool) → ℝ),
          ∑ b : Bool, ∑ y : Fin N → Bool, P0.pmf b * P'.pmf y * (f b * g y) =
          (∑ b : Bool, P0.pmf b * f b) * (∑ y : Fin N → Bool, P'.pmf y * g y) := by
        intro f g
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hV_eq : ∑ i : Fin (N + 1), q i * (1 - q i) = v0 + V' := by
        rw [Fin.sum_univ_succ]
      refine ⟨?_, ?_, ?_⟩
      · change ∑ x, P.pmf x * S x = 0
        rw [hsplit]
        simp_rw [hS_cons, mul_add, Finset.sum_add_distrib]
        have h1 : ∑ b : Bool, ∑ y : Fin N → Bool, P0.pmf b * P'.pmf y * X0 b = 0 := by
          have := hfact X0 (fun _ => 1)
          simp only [mul_one, P'.sum_one] at this
          rw [hX1] at this
          exact this
        have h2 : ∑ b : Bool, ∑ y : Fin N → Bool, P0.pmf b * P'.pmf y * S' y = 0 := by
          have := hfact (fun _ => 1) S'
          simp only [one_mul, mul_one, P0.sum_one] at this
          rw [hE1] at this
          exact this
        linarith
      · change ∑ x, P.pmf x * (S x) ^ 2 = ∑ i : Fin (N + 1), q i * (1 - q i)
        rw [hsplit, hV_eq]
        have hexp : ∀ b y, P0.pmf b * P'.pmf y * (S (Fin.cons b y)) ^ 2 =
            P0.pmf b * P'.pmf y * ((X0 b) ^ 2 * 1) +
            2 * (P0.pmf b * P'.pmf y * (X0 b * S' y)) +
            P0.pmf b * P'.pmf y * (1 * (S' y) ^ 2) := fun b y => by rw [hS_cons]; ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hfact (fun b => (X0 b) ^ 2) (fun _ => 1), hfact X0 S', hfact (fun _ => 1) (fun y => (S' y) ^ 2)]
        have hP0_1 : ∑ b : Bool, P0.pmf b * 1 = 1 := by simp only [mul_one]; exact P0.sum_one
        have hP'_1 : ∑ y : Fin N → Bool, P'.pmf y * 1 = 1 := by simp only [mul_one]; exact P'.sum_one
        rw [hX2, hP'_1, hX1, hE1, hP0_1, hE2]; ring
      · intro hv
        change ∑ x, P.pmf x * (S x) ^ 4 ≤ 3 * (∑ i : Fin (N + 1), q i * (1 - q i)) ^ 2
        rw [hsplit, hV_eq]
        have hexp : ∀ b y, P0.pmf b * P'.pmf y * (S (Fin.cons b y)) ^ 4 =
            P0.pmf b * P'.pmf y * ((X0 b) ^ 4 * 1) +
            4 * (P0.pmf b * P'.pmf y * ((X0 b) ^ 3 * S' y)) +
            6 * (P0.pmf b * P'.pmf y * ((X0 b) ^ 2 * (S' y) ^ 2)) +
            4 * (P0.pmf b * P'.pmf y * (X0 b * (S' y) ^ 3)) +
            P0.pmf b * P'.pmf y * (1 * (S' y) ^ 4) := fun b y => by rw [hS_cons]; ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hfact (fun b => (X0 b) ^ 4) (fun _ => 1),
          hfact (fun b => (X0 b) ^ 3) S',
          hfact (fun b => (X0 b) ^ 2) (fun y => (S' y) ^ 2),
          hfact X0 (fun y => (S' y) ^ 3),
          hfact (fun _ => 1) (fun y => (S' y) ^ 4)]
        have hP0_1 : ∑ b : Bool, P0.pmf b * 1 = 1 := by simp only [mul_one]; exact P0.sum_one
        have hP'_1 : ∑ y : Fin N → Bool, P'.pmf y * 1 = 1 := by simp only [mul_one]; exact P'.sum_one
        rw [hX4, hP'_1, hE1, hX2, hE2, hX1, hP0_1]
        have h4' : ∑ y : Fin N → Bool, P'.pmf y * (S' y) ^ 4 ≤ 3 * V' ^ 2 := hE4 (fun i => hv i.succ)
        have hv0 : 1 / 6 ≤ v0 := hv 0
        have hv0_nn : 0 ≤ v0 := mul_nonneg (hq0 0) (by linarith [hq1 0])
        nlinarith

/-- Chebyshev upper tail bound for independent Bernoullis: `P(S > t) ≤ V / t²`. -/
private lemma chebyshev_bernProd {N : ℕ} (q : Fin N → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    let P := bernProdDist q hq0 hq1
    let S : (Fin N → Bool) → ℝ := fun x => ∑ i : Fin N, ((if x i then (1 : ℝ) else 0) - q i)
    (∑ x : Fin N → Bool, if S x > t then P.pmf x else 0) ≤
      (∑ i : Fin N, q i * (1 - q i)) / t ^ 2 := by
  dsimp only
  set P := bernProdDist q hq0 hq1
  set S : (Fin N → Bool) → ℝ := fun x => ∑ i : Fin N, ((if x i then (1 : ℝ) else 0) - q i)
  have hvar := (bernProdDist_moments N q hq0 hq1).2.1
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  calc (∑ x : Fin N → Bool, if S x > t then P.pmf x else 0) * t ^ 2
      = ∑ x : Fin N → Bool, (if S x > t then P.pmf x else 0) * t ^ 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ x : Fin N → Bool, P.pmf x * (S x) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (by nlinarith) (P.nonneg x)
        · rw [zero_mul]; exact mul_nonneg (P.nonneg x) (sq_nonneg _)
    _ = ∑ i : Fin N, q i * (1 - q i) := hvar

/-- Two-sided Chebyshev bound for independent Bernoullis: `P(|S| > t) ≤ V / t²`. -/
private lemma chebyshev_abs_bernProd {N : ℕ} (q : Fin N → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    let P := bernProdDist q hq0 hq1
    let S : (Fin N → Bool) → ℝ := fun x => ∑ i : Fin N, ((if x i then (1 : ℝ) else 0) - q i)
    (∑ x : Fin N → Bool, if |S x| > t then P.pmf x else 0) ≤
      (∑ i : Fin N, q i * (1 - q i)) / t ^ 2 := by
  dsimp only
  set P := bernProdDist q hq0 hq1
  set S : (Fin N → Bool) → ℝ := fun x => ∑ i : Fin N, ((if x i then (1 : ℝ) else 0) - q i)
  have hvar := (bernProdDist_moments N q hq0 hq1).2.1
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  calc (∑ x : Fin N → Bool, if |S x| > t then P.pmf x else 0) * t ^ 2
      = ∑ x : Fin N → Bool, (if |S x| > t then P.pmf x else 0) * t ^ 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ x : Fin N → Bool, P.pmf x * (S x) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with h
        · have hsq : t ^ 2 ≤ (S x) ^ 2 := by
            rw [← sq_abs (S x)]
            exact pow_le_pow_left₀ ht.le h.le 2
          exact mul_le_mul_of_nonneg_left hsq (P.nonneg x)
        · rw [zero_mul]; exact mul_nonneg (P.nonneg x) (sq_nonneg _)
    _ = ∑ i : Fin N, q i * (1 - q i) := hvar

/-- **4th-Moment Paley–Zygmund Lower Bound (Zero CLT / Zero Berry–Esseen!):**
    For `Z ~ Bin(N, p)` with `N ≥ 1` and `1/4 ≤ p ≤ 1/2`, letting `σ = √(N p (1 - p))`,
    for every `t ∈ [0, 1 / (2 √3)]`,
    `P(N * p - Z ≥ t * σ) ≥ (1 / (2 √3) - t)²`. -/
private lemma paley_zygmund_binom {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp1 : 1 / 4 ≤ p) (hp2 : p ≤ 1 / 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (2 * Real.sqrt 3)) :
    let P := bernProdDist (fun _ : Fin N => p) (fun _ => by linarith) (fun _ => by linarith)
    let Y : (Fin N → Bool) → ℝ := fun x => (N : ℝ) * p - ∑ i : Fin N, (if x i then (1 : ℝ) else 0)
    let σ : ℝ := Real.sqrt ((N : ℝ) * p * (1 - p))
    (1 / (2 * Real.sqrt 3) - t) ^ 2 ≤
      ∑ x : Fin N → Bool, if Y x ≥ t * σ then P.pmf x else 0 := by
  dsimp only
  set q : Fin N → ℝ := fun _ => p
  have hq0 : ∀ i : Fin N, 0 ≤ q i := fun _ => by dsimp [q]; linarith
  have hq1 : ∀ i : Fin N, q i ≤ 1 := fun _ => by dsimp [q]; linarith
  set P := bernProdDist q hq0 hq1
  set S : (Fin N → Bool) → ℝ := fun x => ∑ i : Fin N, ((if x i then (1 : ℝ) else 0) - p)
  set Y : (Fin N → Bool) → ℝ := fun x => (N : ℝ) * p - ∑ i : Fin N, (if x i then (1 : ℝ) else 0)
  have hY_eq : ∀ x, Y x = -S x := fun x => by
    dsimp [Y, S]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  set V : ℝ := (N : ℝ) * p * (1 - p)
  set σ : ℝ := Real.sqrt V
  have hV_pos : 0 < V := by
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    exact mul_pos (mul_pos hN' (by linarith)) (by linarith)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hV_pos
  have hσ_sq : σ ^ 2 = V := Real.sq_sqrt hV_pos.le
  obtain ⟨hE1, hE2, hE4⟩ := bernProdDist_moments N q hq0 hq1
  have hV_sum : ∑ _i : Fin N, p * (1 - p) = V := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [V]; ring
  have hEY1 : ∑ x, P.pmf x * Y x = 0 := by
    simp_rw [hY_eq, mul_neg, Finset.sum_neg_distrib]; dsimp [S, q] at hE1; rw [hE1, neg_zero]
  have hEY2 : ∑ x, P.pmf x * (Y x) ^ 2 = σ ^ 2 := by
    simp_rw [hY_eq, neg_sq]; dsimp [S, q] at hE2; rw [hE2, hV_sum, hσ_sq]
  have hEY4 : ∑ x, P.pmf x * (Y x) ^ 4 ≤ 3 * σ ^ 4 := by
    have h4eq : ∀ x, (Y x) ^ 4 = (S x) ^ 4 := fun x => by rw [hY_eq]; ring
    simp_rw [h4eq]
    have hv : ∀ i : Fin N, 1 / 6 ≤ q i * (1 - q i) := fun _ => by dsimp [q]; nlinarith
    have h := hE4 hv
    dsimp [S, q] at h
    rw [hV_sum] at h
    calc ∑ x, P.pmf x * (S x) ^ 4 ≤ 3 * V ^ 2 := h
      _ = 3 * σ ^ 4 := by rw [← hσ_sq]; ring
  -- Step 1: Polynomial identity `c³ y⁴ - 3 c y² + 2 |y| = |y| (c |y| - 1)² (c |y| + 2) ≥ 0`
  -- at `c = 1 / (σ √3)` gives `E[|Y|] ≥ σ / √3`.
  set c0 : ℝ := 1 / (σ * Real.sqrt 3)
  have hc0_pos : 0 < c0 := div_pos one_pos (mul_pos hσ_pos (Real.sqrt_pos.mpr (by norm_num)))
  have hpoly : ∀ y : ℝ, 3 * c0 * y ^ 2 - c0 ^ 3 * y ^ 4 ≤ 2 * |y| := by
    intro y
    have h1 : 0 ≤ |y| * (c0 * |y| - 1) ^ 2 * (c0 * |y| + 2) :=
      mul_nonneg (mul_nonneg (abs_nonneg y) (sq_nonneg _)) (by nlinarith [abs_nonneg y])
    have h2 : |y| ^ 2 = y ^ 2 := sq_abs y
    have h3 : |y| ^ 4 = y ^ 4 := by
      calc |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
        _ = (y ^ 2) ^ 2 := by rw [h2]
        _ = y ^ 4 := by ring
    have hexp : |y| * (c0 * |y| - 1) ^ 2 * (c0 * |y| + 2) =
        c0 ^ 3 * |y| ^ 4 - 3 * c0 * |y| ^ 2 + 2 * |y| := by ring
    rw [h2, h3] at hexp
    linarith
  have hEabs : σ / Real.sqrt 3 ≤ ∑ x, P.pmf x * |Y x| := by
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpoly (Y x)) (P.nonneg x)
    have hlhs : ∑ x, P.pmf x * (3 * c0 * (Y x) ^ 2 - c0 ^ 3 * (Y x) ^ 4) =
        3 * c0 * (∑ x, P.pmf x * (Y x) ^ 2) - c0 ^ 3 * (∑ x, P.pmf x * (Y x) ^ 4) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun x _ => by ring
    have hrhs : ∑ x, P.pmf x * (2 * |Y x|) = 2 * ∑ x, P.pmf x * |Y x| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hlhs, hrhs, hEY2] at hsum
    have hlow : 2 * (σ / Real.sqrt 3) ≤ 3 * c0 * σ ^ 2 - c0 ^ 3 * (3 * σ ^ 4) := by
      have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      dsimp [c0]
      field_simp [hσ_pos.ne', hrt3]
      nlinarith [hsq3]
    have hbound : 3 * c0 * σ ^ 2 - c0 ^ 3 * (3 * σ ^ 4) ≤
        3 * c0 * σ ^ 2 - c0 ^ 3 * (∑ x, P.pmf x * (Y x) ^ 4) := by
      have : 0 ≤ c0 ^ 3 := pow_nonneg hc0_pos.le 3
      nlinarith
    linarith
  -- Step 2: `E[Y_+] = (1/2) E[|Y|] ≥ σ / (2 √3)`, hence `E[Y · 1_{Y ≥ tσ}] ≥ (1/(2√3) - t) σ`.
  have hEY_tail : (1 / (2 * Real.sqrt 3) - t) * σ ≤
      ∑ x, if Y x ≥ t * σ then P.pmf x * Y x else 0 := by
    have hpos_part : ∑ x, P.pmf x * (max (Y x) 0) = (1 / 2 : ℝ) * ∑ x, P.pmf x * |Y x| := by
      have hpt : ∀ x, P.pmf x * max (Y x) 0 = (1 / 2 : ℝ) * (P.pmf x * |Y x|) + (1 / 2 : ℝ) * (P.pmf x * Y x) := by
        intro x
        by_cases hy : 0 ≤ Y x
        · rw [max_eq_left hy, abs_of_nonneg hy]; ring
        · push Not at hy; rw [max_eq_right hy.le, abs_of_neg hy]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hEY1]; ring
    have hdiff : ∀ x, P.pmf x * max (Y x) 0 - (if Y x ≥ t * σ then P.pmf x * Y x else 0) ≤
        P.pmf x * (t * σ) := by
      intro x
      by_cases h : Y x ≥ t * σ
      · rw [if_pos h, max_eq_left (le_trans (mul_nonneg ht0 hσ_pos.le) h)]
        have : 0 ≤ P.pmf x * (t * σ) := mul_nonneg (P.nonneg x) (mul_nonneg ht0 hσ_pos.le)
        linarith
      · rw [if_neg h, sub_zero]
        have hlt : Y x < t * σ := not_le.mp h
        refine mul_le_mul_of_nonneg_left ?_ (P.nonneg x)
        exact max_le hlt.le (mul_nonneg ht0 hσ_pos.le)
    have hsum_diff : (∑ x, P.pmf x * max (Y x) 0) -
        (∑ x, if Y x ≥ t * σ then P.pmf x * Y x else 0) ≤ t * σ := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ x, (P.pmf x * max (Y x) 0 - if Y x ≥ t * σ then P.pmf x * Y x else 0)
          ≤ ∑ x, P.pmf x * (t * σ) := Finset.sum_le_sum fun x _ => hdiff x
        _ = t * σ := by rw [← Finset.sum_mul, P.sum_one, one_mul]
    rw [hpos_part] at hsum_diff
    have h1 : (1 / (2 * Real.sqrt 3)) * σ = (1 / 2 : ℝ) * (σ / Real.sqrt 3) := by ring
    linarith
  -- Step 3: Cauchy–Schwarz: `(E[Y · 1_{Y ≥ tσ}])² ≤ E[Y²] · P(Y ≥ tσ) = σ² · P(Y ≥ tσ)`.
  set A := ∑ x, if Y x ≥ t * σ then P.pmf x * Y x else 0
  set prob := ∑ x, if Y x ≥ t * σ then P.pmf x else 0
  have hCS : A ^ 2 ≤ σ ^ 2 * prob := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Bool))
      (fun x => if Y x ≥ t * σ then Real.sqrt (P.pmf x) * Y x else 0)
      (fun x => if Y x ≥ t * σ then Real.sqrt (P.pmf x) else 0)
    have hleft : ∑ x : Fin N → Bool,
        (if Y x ≥ t * σ then Real.sqrt (P.pmf x) * Y x else 0) *
        (if Y x ≥ t * σ then Real.sqrt (P.pmf x) else 0) = A := by
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · calc Real.sqrt (P.pmf x) * Y x * Real.sqrt (P.pmf x)
            = (Real.sqrt (P.pmf x) * Real.sqrt (P.pmf x)) * Y x := by ring
          _ = P.pmf x * Y x := by rw [Real.mul_self_sqrt (P.nonneg x)]
      · ring
    have hr1 : ∑ x : Fin N → Bool, (if Y x ≥ t * σ then Real.sqrt (P.pmf x) * Y x else 0) ^ 2 ≤ σ ^ 2 := by
      rw [← hEY2]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      · rw [mul_pow, Real.sq_sqrt (P.nonneg x)]
      · rw [zero_pow (by norm_num)]; exact mul_nonneg (P.nonneg x) (sq_nonneg _)
    have hr2 : ∑ x : Fin N → Bool, (if Y x ≥ t * σ then Real.sqrt (P.pmf x) else 0) ^ 2 = prob := by
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · exact Real.sq_sqrt (P.nonneg x)
      · simp
    rw [hleft, hr2] at hcs
    have hprob_nn : 0 ≤ prob := Finset.sum_nonneg fun x _ => by split_ifs; exact P.nonneg x; exact le_rfl
    exact le_trans hcs (mul_le_mul_of_nonneg_right hr1 hprob_nn)
  have hnonneg : 0 ≤ (1 / (2 * Real.sqrt 3) - t) * σ :=
    mul_nonneg (by linarith) hσ_pos.le
  have hsq_le : ((1 / (2 * Real.sqrt 3) - t) * σ) ^ 2 ≤ σ ^ 2 * prob :=
    le_trans (pow_le_pow_left₀ hnonneg hEY_tail 2) hCS
  have hsq_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ_pos
  nlinarith [show ((1 / (2 * Real.sqrt 3) - t) * σ) ^ 2 = σ ^ 2 * (1 / (2 * Real.sqrt 3) - t) ^ 2 by ring]

/-- **Random Binning Collision Bound:** Given `N ≥ 1`, `L ≥ 1`, `M1 ≥ 1`, `t : ℕ`,
    encoder `φ : (Fin N → Bool) → Fin L`, codebook `C : Fin L → (Fin N → Bool)`, and `p ∈ [0, 1]`,
    under `B ~ Unif({0,1}^N)` and `Z ~ Bern(p)^N` independent with `Y = B ⊕ Z`, there exists
    a deterministic hash `h : Fin L → Fin M1` whose collision probability is at most
    `(L : ℝ) / M1 * (∑_{j ≤ t} C(N, j)) / 2^N`. -/
private lemma random_binning_exists {N L M1 : ℕ} (hM1 : 0 < M1) (t : ℕ)
    (φ : (Fin N → Bool) → Fin L) (C : Fin L → (Fin N → Bool))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let PBZ : ProbDist ((Fin N → Bool) × (Fin N → Bool)) :=
      (ProbDist.uniform : ProbDist (Fin N → Bool)).prod
        (bernProdDist (fun _ : Fin N => p) (fun _ => hp0) (fun _ => hp1))
    let Yfun : (Fin N → Bool) × (Fin N → Bool) → (Fin N → Bool) :=
      fun bz i => xor (bz.1 i) (bz.2 i)
    ∃ h : Fin L → Fin M1,
      (∑ bz : (Fin N → Bool) × (Fin N → Bool),
        if ∃ u' : Fin L, u' ≠ φ bz.1 ∧ h u' = h (φ bz.1) ∧ hammingDist (C u') (Yfun bz) ≤ t
        then PBZ.pmf bz else 0) ≤
      (L : ℝ) / (M1 : ℝ) * ((∑ j ∈ Finset.range (t + 1), (Nat.choose N j : ℝ)) / (2 : ℝ) ^ N) := by
  classical
  dsimp only
  haveI : Nonempty (Fin M1) := ⟨⟨0, hM1⟩⟩
  set U := (ProbDist.uniform : ProbDist (Fin M1))
  set W := iidDist U L
  set PBZ : ProbDist ((Fin N → Bool) × (Fin N → Bool)) :=
    (ProbDist.uniform : ProbDist (Fin N → Bool)).prod
      (bernProdDist (fun _ : Fin N => p) (fun _ => hp0) (fun _ => hp1))
  set Yfun : (Fin N → Bool) × (Fin N → Bool) → (Fin N → Bool) :=
    fun bz i => xor (bz.1 i) (bz.2 i)
  let collProb : (Fin L → Fin M1) → ℝ := fun h =>
    ∑ bz : (Fin N → Bool) × (Fin N → Bool),
      if ∃ u' : Fin L, u' ≠ φ bz.1 ∧ h u' = h (φ bz.1) ∧ hammingDist (C u') (Yfun bz) ≤ t
      then PBZ.pmf bz else 0
  -- Pairwise collision probability under uniform hash `H ~ W`: `P(H u' = H u) = 1 / M1` for `u' ≠ u`.
  have hpair : ∀ (u u' : Fin L), u' ≠ u →
      ∑ h : Fin L → Fin M1, W.pmf h * (if h u' = h u then (1 : ℝ) else 0) = 1 / (M1 : ℝ) := by
    intro u u' hne
    have hind : ∀ h : Fin L → Fin M1, (if h u' = h u then (1 : ℝ) else 0) =
        ∑ m : Fin M1, (if h u = m then (1 : ℝ) else 0) * (if h u' = m then (1 : ℝ) else 0) := by
      intro h
      rw [Finset.sum_eq_single (h u)]
      · by_cases heq : h u' = h u <;> simp [heq]
      · intro m _ hm; simp [hm.symm]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    simp_rw [hind, Finset.mul_sum]
    rw [Finset.sum_comm]
    have heach : ∀ m : Fin M1,
        ∑ h : Fin L → Fin M1, W.pmf h *
          ((if h u = m then (1 : ℝ) else 0) * (if h u' = m then (1 : ℝ) else 0)) =
        (1 / (M1 : ℝ)) * (1 / (M1 : ℝ)) := by
      intro m
      rw [iidDist_sum_two_coords U (fun a => if a = m then (1 : ℝ) else 0)
        (fun a => if a = m then (1 : ℝ) else 0) hne.symm]
      have h1 : ∑ a : Fin M1, U.pmf a * (if a = m then (1 : ℝ) else 0) = 1 / (M1 : ℝ) := by
        rw [Finset.sum_eq_single m]
        · simp [U, ProbDist.uniform]
        · intro a _ ha; simp [ha]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [h1]
    rw [Finset.sum_congr rfl fun m _ => heach m, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hM1ne : (M1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM1)
    field_simp [hM1ne]
  -- Marginal of `Y = B ⊕ Z` is uniform on `Fin N → Bool`!
  have hY_ball : ∀ c : Fin N → Bool,
      ∑ bz : (Fin N → Bool) × (Fin N → Bool),
        PBZ.pmf bz * (if hammingDist c (Yfun bz) ≤ t then (1 : ℝ) else 0) =
      (∑ j ∈ Finset.range (t + 1), (Nat.choose N j : ℝ)) / (2 : ℝ) ^ N := by
    intro c
    let e : ((Fin N → Bool) × (Fin N → Bool)) ≃ ((Fin N → Bool) × (Fin N → Bool)) :=
      { toFun := fun bz => (fun i => xor (bz.1 i) (bz.2 i), bz.2)
        invFun := fun yz => (fun i => xor (yz.1 i) (yz.2 i), yz.2)
        left_inv := fun ⟨b, z⟩ => Prod.ext (funext fun i => by simp) rfl
        right_inv := fun ⟨y, z⟩ => Prod.ext (funext fun i => by simp) rfl }
    rw [← Fintype.sum_equiv e.symm
      (fun yz => PBZ.pmf (e.symm yz) * (if hammingDist c (Yfun (e.symm yz)) ≤ t then (1 : ℝ) else 0))
      (fun bz => PBZ.pmf bz * (if hammingDist c (Yfun bz) ≤ t then (1 : ℝ) else 0))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hcard : (Fintype.card (Fin N → Bool) : ℝ) = (2 : ℝ) ^ N := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hterm : ∀ y z : Fin N → Bool,
        PBZ.pmf (e.symm (y, z)) * (if hammingDist c (Yfun (e.symm (y, z))) ≤ t then (1 : ℝ) else 0) =
        (1 / (2 : ℝ) ^ N) * (bernProdDist (fun _ : Fin N => p) (fun _ => hp0) (fun _ => hp1)).pmf z *
          (if hammingDist c y ≤ t then (1 : ℝ) else 0) := by
      intro y z
      have hy : Yfun (e.symm (y, z)) = y := by funext i; simp [Yfun, e]
      rw [hy]
      change ((ProbDist.uniform : ProbDist (Fin N → Bool)).pmf _ *
        (bernProdDist (fun _ : Fin N => p) (fun _ => hp0) (fun _ => hp1)).pmf z) * _ = _
      simp [ProbDist.uniform]
    simp_rw [hterm]
    have hsum_y : ∀ y : Fin N → Bool,
        ∑ z : Fin N → Bool, (1 / (2 : ℝ) ^ N) *
          (bernProdDist (fun _ : Fin N => p) (fun _ => hp0) (fun _ => hp1)).pmf z *
          (if hammingDist c y ≤ t then (1 : ℝ) else 0) =
        if hammingDist c y ≤ t then (1 / (2 : ℝ) ^ N) else 0 := by
      intro y
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        (bernProdDist (fun _ : Fin N => p) (fun _ => hp0) (fun _ => hp1)).sum_one, mul_one]
      split_ifs <;> ring
    simp_rw [hsum_y, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsymm : Finset.univ.filter (fun y : Fin N → Bool => hammingDist c y ≤ t) =
        Finset.univ.filter (fun y : Fin N → Bool => hammingDist y c ≤ t) := by
      ext y; simp [hammingDist_comm]
    rw [hsymm, card_hammingBall]
    ring
  -- Union bound + linearity of expectation over `H ~ W`.
  have hexp : ∑ h : Fin L → Fin M1, W.pmf h * collProb h ≤
      (L : ℝ) / (M1 : ℝ) * ((∑ j ∈ Finset.range (t + 1), (Nat.choose N j : ℝ)) / (2 : ℝ) ^ N) := by
    have hbound1 : ∀ h : Fin L → Fin M1, collProb h ≤
        ∑ bz : (Fin N → Bool) × (Fin N → Bool), PBZ.pmf bz *
          ∑ u' : Fin L, if u' ≠ φ bz.1 ∧ h u' = h (φ bz.1) ∧ hammingDist (C u') (Yfun bz) ≤ t
            then (1 : ℝ) else 0 := by
      intro h
      dsimp [collProb]
      refine Finset.sum_le_sum fun bz _ => ?_
      split_ifs with hex
      · obtain ⟨u₀, hu₀⟩ := hex
        calc PBZ.pmf bz = PBZ.pmf bz * 1 := (mul_one _).symm
          _ ≤ PBZ.pmf bz * ∑ u' : Fin L,
                if u' ≠ φ bz.1 ∧ h u' = h (φ bz.1) ∧ hammingDist (C u') (Yfun bz) ≤ t then (1 : ℝ) else 0 := by
              refine mul_le_mul_of_nonneg_left ?_ (PBZ.nonneg bz)
              calc (1 : ℝ) = if u₀ ≠ φ bz.1 ∧ h u₀ = h (φ bz.1) ∧ hammingDist (C u₀) (Yfun bz) ≤ t then (1 : ℝ) else 0 :=
                    (ite_eq_left hu₀).symm
                _ ≤ ∑ u' : Fin L,
                      if u' ≠ φ bz.1 ∧ h u' = h (φ bz.1) ∧ hammingDist (C u') (Yfun bz) ≤ t then (1 : ℝ) else 0 :=
                    Finset.single_le_sum
                      (f := fun u' : Fin L => if u' ≠ φ bz.1 ∧ h u' = h (φ bz.1) ∧ hammingDist (C u') (Yfun bz) ≤ t then (1 : ℝ) else 0)
                      (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u₀)
      · exact mul_nonneg (PBZ.nonneg bz) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    calc ∑ h : Fin L → Fin M1, W.pmf h * collProb h
        ≤ ∑ h : Fin L → Fin M1, W.pmf h *
            ∑ bz, PBZ.pmf bz * ∑ u' : Fin L,
              if u' ≠ φ bz.1 ∧ h u' = h (φ bz.1) ∧ hammingDist (C u') (Yfun bz) ≤ t then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hbound1 h) (W.nonneg h)
      _ = ∑ bz, PBZ.pmf bz * ∑ u' : Fin L,
            ∑ h : Fin L → Fin M1, W.pmf h *
              (if u' ≠ φ bz.1 ∧ h u' = h (φ bz.1) ∧ hammingDist (C u') (Yfun bz) ≤ t then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun bz _ => ?_
          trans (∑ u' : Fin L, ∑ h : Fin L → Fin M1,
              W.pmf h * (PBZ.pmf bz * if u' ≠ φ bz.1 ∧ h u' = h (φ bz.1) ∧ hammingDist (C u') (Yfun bz) ≤ t then (1 : ℝ) else 0))
          · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun h _ => by ring
      _ ≤ ∑ bz, PBZ.pmf bz * ∑ u' : Fin L,
            (1 / (M1 : ℝ)) * (if hammingDist (C u') (Yfun bz) ≤ t then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun bz _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u' _ => ?_) (PBZ.nonneg bz)
          by_cases hne : u' ≠ φ bz.1
          · by_cases hd : hammingDist (C u') (Yfun bz) ≤ t
            · have hcond : ∀ h : Fin L → Fin M1,
                  (if u' ≠ φ bz.1 ∧ h u' = h (φ bz.1) ∧ hammingDist (C u') (Yfun bz) ≤ t then (1 : ℝ) else 0) =
                  (if h u' = h (φ bz.1) then (1 : ℝ) else 0) := fun h => by
                by_cases hh : h u' = h (φ bz.1) <;> simp [hne, hd, hh]
              simp_rw [hcond, ite_eq_left hd, mul_one]
              exact (hpair (φ bz.1) u' hne).le
            · simp [hd]
          · simp only [hne, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
            positivity
      _ = (1 / (M1 : ℝ)) * ∑ u' : Fin L, ∑ bz,
            PBZ.pmf bz * (if hammingDist (C u') (Yfun bz) ≤ t then (1 : ℝ) else 0) := by
          have hpull : ∀ bz, PBZ.pmf bz * ∑ u' : Fin L,
              (1 / (M1 : ℝ)) * (if hammingDist (C u') (Yfun bz) ≤ t then (1 : ℝ) else 0) =
              (1 / (M1 : ℝ)) * ∑ u' : Fin L,
                PBZ.pmf bz * (if hammingDist (C u') (Yfun bz) ≤ t then (1 : ℝ) else 0) := fun bz => by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u' _ => by ring
          simp_rw [hpull]
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_comm
      _ = (L : ℝ) / (M1 : ℝ) * ((∑ j ∈ Finset.range (t + 1), (Nat.choose N j : ℝ)) / (2 : ℝ) ^ N) := by
          simp_rw [hY_ball, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact exists_le_of_expectation_le W collProb hexp

/-- **Lucky & Unlucky `Bin(n, 1/2)` Bounds (Zero CLT / Zero Stirling!):**
    For `s ~ Unif(Fin n → Bool)`, `N0(s) = #{i | s i = false}`, and `G(s) = (2 N0(s) - n) / √n`:
    1. `P(-20 ≤ G(s) ≤ -1/100) ≥ 1/2 - 1/200 - 1/800 - 1/√n`,
    2. `P(0 ≤ G(s) ≤ 3) ≥ 1/2 - 1/18`. -/
private lemma binom_half_lucky_unlucky {n : ℕ} (hn : 1 ≤ n) :
    let U : ProbDist (Fin n → Bool) := ProbDist.uniform
    let N0 : (Fin n → Bool) → ℕ := fun s => (Finset.univ.filter (fun i => s i = false)).card
    let G : (Fin n → Bool) → ℝ := fun s => (2 * (N0 s : ℝ) - (n : ℝ)) / Real.sqrt (n : ℝ)
    (1 / 2 - 1 / 200 - 1 / 800 - 1 / Real.sqrt (n : ℝ) ≤
      ∑ s : Fin n → Bool, if -20 ≤ G s ∧ G s ≤ -(1 / 100 : ℝ) then U.pmf s else 0) ∧
    (1 / 2 - 1 / 18 ≤
      ∑ s : Fin n → Bool, if 0 ≤ G s ∧ G s ≤ 3 then U.pmf s else 0) := by
  classical
  dsimp only
  set U : ProbDist (Fin n → Bool) := ProbDist.uniform
  set N0 : (Fin n → Bool) → ℕ := fun s => (Finset.univ.filter (fun i => s i = false)).card
  set G : (Fin n → Bool) → ℝ := fun s => (2 * (N0 s : ℝ) - (n : ℝ)) / Real.sqrt (n : ℝ)
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hU_pmf : ∀ s : Fin n → Bool, U.pmf s = 1 / (2 : ℝ) ^ n := fun _ => by
    simp [U, ProbDist.uniform]
  have hU_eq_bern : U = bernProdDist (fun _ : Fin n => (1 / 2 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num) := by
    refine probDist_ext fun s => ?_
    rw [hU_pmf]
    change 1 / (2 : ℝ) ^ n = ∏ i : Fin n, (ProbDist.bernoulli (1 / 2) _ _).pmf (s i)
    have h1 : ∀ i : Fin n, (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)).pmf (s i) = 1 / 2 := by
      intro i; cases s i <;> simp [ProbDist.bernoulli] <;> norm_num
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      one_div_pow]
  -- Exact negation symmetry `s ↦ !s` flips `G(s)` to `-G(s)`!
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun s i => !(s i)
      invFun := fun s i => !(s i)
      left_inv := fun s => by funext i; simp
      right_inv := fun s => by funext i; simp }
  have hN0_flip : ∀ s, N0 (flip s) + N0 s = n := by
    intro s
    dsimp [N0, flip]
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => (!(s i)) = false))
        (Finset.univ.filter (fun i : Fin n => s i = false)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases hs : s i <;> simp [hs] at h1 h2
    have hunion : Finset.univ.filter (fun i : Fin n => (!(s i)) = false) ∪
        Finset.univ.filter (fun i : Fin n => s i = false) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases s i <;> simp
    have hcard_u := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard_u
    exact hcard_u.symm
  have hG_flip : ∀ s, G (flip s) = -G s := by
    intro s
    have h : (N0 (flip s) : ℝ) + (N0 s : ℝ) = (n : ℝ) := by exact_mod_cast hN0_flip s
    dsimp [G]
    rw [show 2 * (N0 (flip s) : ℝ) - (n : ℝ) = -(2 * (N0 s : ℝ) - (n : ℝ)) by linarith, neg_div]
  have hsymm_prob : ∀ P : ℝ → Prop, [DecidablePred P] →
      (∑ s, if P (G s) then U.pmf s else 0) = (∑ s, if P (-G s) then U.pmf s else 0) := by
    intro P _
    rw [← Fintype.sum_equiv flip (fun s => if P (G (flip s)) then U.pmf (flip s) else 0)
      (fun s => if P (G s) then U.pmf s else 0) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun s _ => by rw [hG_flip, hU_pmf, hU_pmf]
  -- `P(G ≤ 0) ≥ 1/2` and `P(G ≥ 0) ≥ 1/2`.
  have hG_le0 : 1 / 2 ≤ ∑ s, if G s ≤ 0 then U.pmf s else 0 := by
    have h1 : (∑ s, if G s ≤ 0 then U.pmf s else 0) = (∑ s, if 0 ≤ G s then U.pmf s else 0) := by
      have := hsymm_prob (fun x => x ≤ 0)
      simpa using this
    have h2 : 1 ≤ (∑ s, if G s ≤ 0 then U.pmf s else 0) + (∑ s, if 0 ≤ G s then U.pmf s else 0) := by
      rw [← Finset.sum_add_distrib, ← U.sum_one]
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases h : G s ≤ 0
      · rw [if_pos h]; split_ifs <;> linarith [U.nonneg s]
      · rw [if_neg h, if_pos (le_of_not_ge h)]; linarith
    linarith
  have hG_ge0 : 1 / 2 ≤ ∑ s, if 0 ≤ G s then U.pmf s else 0 := by
    have := hsymm_prob (fun x => x ≤ 0)
    have h1 : (∑ s, if G s ≤ 0 then U.pmf s else 0) = (∑ s, if 0 ≤ G s then U.pmf s else 0) := by
      simpa using this
    linarith
  -- Tail bound via Chebyshev + symmetry: `P(G > t) = P(G < -t) ≤ 1 / (2 * t²)` for `t > 0`.
  have htail : ∀ {t : ℝ}, 0 < t →
      (∑ s, if G s > t then U.pmf s else 0) ≤ 1 / (2 * t ^ 2) := by
    intro t ht
    have hsym : (∑ s, if G s > t then U.pmf s else 0) = (∑ s, if G s < -t then U.pmf s else 0) := by
      have := hsymm_prob (fun x => x > t)
      convert this using 1
      refine Finset.sum_congr rfl fun s _ => ?_
      have : (-G s > t) ↔ (G s < -t) := by constructor <;> intro h <;> linarith
      simp [this]
    have hsum_abs : (∑ s, if G s > t then U.pmf s else 0) + (∑ s, if G s < -t then U.pmf s else 0) =
        ∑ s, if |G s| > t then U.pmf s else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h1 : G s > t
      · have h2 : ¬ (G s < -t) := by linarith
        have h3 : |G s| > t := lt_of_lt_of_le h1 (le_abs_self _)
        simp [h1, h2, h3]
      · by_cases h2 : G s < -t
        · have h3 : |G s| > t := by rw [abs_of_neg (by linarith)]; linarith
          simp [h1, h2, h3]
        · have h3 : ¬ (|G s| > t) := by
            push Not at h1 h2 ⊢; exact abs_le.mpr ⟨by linarith, h1⟩
          simp [h1, h2, h3]
    -- Relate `|G s| > t` to `|S s| > t * √n / 2` where `S s = ∑ i, ((if s i then 1 else 0) - 1/2)`.
    have hcheb : (∑ s, if |G s| > t then U.pmf s else 0) ≤ 1 / t ^ 2 := by
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hS_eq : ∀ s : Fin n → Bool,
          |G s| > t ↔ |∑ i : Fin n, ((if s i then (1 : ℝ) else 0) - 1 / 2)| > t * Real.sqrt (n : ℝ) / 2 := by
        intro s
        have hN1 : (Finset.univ.filter (fun i : Fin n => s i = true)).card + N0 s = n := by
          have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => s i = true))
              (Finset.univ.filter (fun i : Fin n => s i = false)) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; rw [h1] at h2; cases h2
          have hunion : Finset.univ.filter (fun i : Fin n => s i = true) ∪
              Finset.univ.filter (fun i : Fin n => s i = false) = Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            cases s i <;> simp
          dsimp [N0]; rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        have hsum_s : ∑ i : Fin n, ((if s i then (1 : ℝ) else 0) - 1 / 2) =
            -((2 * (N0 s : ℝ) - (n : ℝ)) / 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h1 : ∑ i : Fin n, (if s i then (1 : ℝ) else 0) =
              ((Finset.univ.filter (fun i : Fin n => s i = true)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have h2 : ((Finset.univ.filter (fun i : Fin n => s i = true)).card : ℝ) + (N0 s : ℝ) = (n : ℝ) := by
            exact_mod_cast hN1
          rw [h1]; linarith
        rw [hsum_s, abs_neg]
        dsimp [G]
        rw [abs_div, abs_of_pos hsqrt_pos, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          gt_iff_lt, gt_iff_lt, lt_div_iff₀ hsqrt_pos,
          div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
      have hconv : (∑ s, if |G s| > t then U.pmf s else 0) =
          ∑ s, if |∑ i : Fin n, ((if s i then (1 : ℝ) else 0) - 1 / 2)| > t * Real.sqrt (n : ℝ) / 2
            then (bernProdDist (fun _ : Fin n => (1 / 2 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num)).pmf s
            else 0 := by
        rw [hU_eq_bern]
        refine Finset.sum_congr rfl fun s _ => by simp only [hS_eq]
      rw [hconv]
      have hc := chebyshev_abs_bernProd (fun _ : Fin n => (1 / 2 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num)
        (t := t * Real.sqrt (n : ℝ) / 2) (by positivity)
      refine le_trans hc ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsq : (t * Real.sqrt (n : ℝ) / 2) ^ 2 = t ^ 2 * (n : ℝ) / 4 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      rw [hsq]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have ht_ne : t ^ 2 ≠ 0 := (sq_pos_of_pos ht).ne'
      field_simp [hn_ne, ht_ne]
      norm_num
    have hhalf : 1 / (2 * t ^ 2) = (1 / 2 : ℝ) * (1 / t ^ 2) := by ring
    linarith
  constructor
  · -- Part 1: `P(-20 ≤ G ≤ -1/100) ≥ P(G ≤ 0) - P(G < -20) - P(-1/100 < G ≤ 0)`.
    have hlt20 : (∑ s, if G s < -20 then U.pmf s else 0) ≤ 1 / 800 := by
      have hsym : (∑ s, if G s < -20 then U.pmf s else 0) = (∑ s, if G s > 20 then U.pmf s else 0) := by
        have := hsymm_prob (fun x => x < -20)
        convert this using 1
        refine Finset.sum_congr rfl fun s _ => ?_
        have : (-G s < -20) ↔ (G s > 20) := by constructor <;> intro h <;> linarith
        simp [this]
      rw [hsym]
      calc (∑ s, if G s > 20 then U.pmf s else 0) ≤ 1 / (2 * (20 : ℝ) ^ 2) := htail (by norm_num)
        _ = 1 / 800 := by norm_num
    -- Upper bound `P(-1/100 < G ≤ 0) ≤ 1/200 + 1/√n` using `central_binom_le`!
    have hband : (∑ s, if -(1 / 100 : ℝ) < G s ∧ G s ≤ 0 then U.pmf s else 0) ≤
        1 / 200 + 1 / Real.sqrt (n : ℝ) := by
      -- Partition over `k = N0 s ∈ Finset.range (n + 1)` with `-(1/100) < (2k - n)/√n ≤ 0`.
      let Kset : Finset ℕ := (Finset.range (n + 1)).filter
        (fun k => -(1 / 100 : ℝ) < (2 * (k : ℝ) - (n : ℝ)) / Real.sqrt (n : ℝ) ∧
          (2 * (k : ℝ) - (n : ℝ)) / Real.sqrt (n : ℝ) ≤ 0)
      have hpart : (∑ s : Fin n → Bool, if -(1 / 100 : ℝ) < G s ∧ G s ≤ 0 then U.pmf s else 0) =
          ∑ k ∈ Kset, (Nat.choose n k : ℝ) / (2 : ℝ) ^ n := by
        have hfib : (∑ s : Fin n → Bool, if -(1 / 100 : ℝ) < G s ∧ G s ≤ 0 then U.pmf s else 0) =
            ∑ k ∈ Kset, ∑ s ∈ Finset.univ.filter (fun s : Fin n → Bool => N0 s = k), U.pmf s := by
          rw [← Finset.sum_filter, ← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Kset,
              Finset.mem_range]
            constructor
            · intro h
              refine ⟨N0 s, ⟨?_, h⟩, rfl⟩
              have : N0 s ≤ n := by
                calc N0 s ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
                  _ = n := by simp
              omega
            · rintro ⟨k, ⟨_, hk⟩, rfl⟩; exact hk
          · intro k₁ _ k₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro s h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact hne (h1.symm.trans h2)
        rw [hfib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [hU_pmf, Finset.sum_const, nsmul_eq_mul]
        have hcnt : ((Finset.univ.filter (fun s : Fin n → Bool => N0 s = k)).card : ℝ) = (Nat.choose n k : ℝ) := by
          have heq : Finset.univ.filter (fun s : Fin n → Bool => N0 s = k) =
              Finset.univ.filter (fun s : Fin n → Bool => hammingDist s (fun _ => true) = k) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, N0, hammingDist]
            have hset : Finset.univ.filter (fun i : Fin n => s i = false) =
                Finset.univ.filter (fun i : Fin n => s i ≠ true) := by
              ext i; cases s i <;> simp
            rw [hset]
          rw [heq]; exact card_hammingSphere n k (fun _ => true)
        rw [hcnt]; ring
      -- Bound `Kset.card ≤ √n / 200 + 1`!
      have hKcard : (Kset.card : ℝ) ≤ Real.sqrt (n : ℝ) / 200 + 1 := by
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
        by_cases hne : Kset.Nonempty
        · let kmin := Kset.min' hne
          let kmax := Kset.max' hne
          have hmin_mem : kmin ∈ Kset := Finset.min'_mem Kset hne
          have hmax_mem : kmax ∈ Kset := Finset.max'_mem Kset hne
          have hmin_cond := (Finset.mem_filter.mp hmin_mem).2
          have hmax_cond := (Finset.mem_filter.mp hmax_mem).2
          have hsub : Kset ⊆ Finset.Icc kmin kmax := fun k hk =>
            Finset.mem_Icc.mpr ⟨Finset.min'_le Kset k hk, Finset.le_max' Kset k hk⟩
          have hk_le : kmin ≤ kmax := Finset.min'_le Kset kmax hmax_mem
          have hcard_le : Kset.card ≤ kmax - kmin + 1 := by
            have := Finset.card_le_card hsub
            rw [Nat.card_Icc] at this
            omega
          have hdiff : (kmax : ℝ) - (kmin : ℝ) ≤ Real.sqrt (n : ℝ) / 200 := by
            have h1 : -(1 / 100 : ℝ) * Real.sqrt (n : ℝ) < 2 * (kmin : ℝ) - (n : ℝ) :=
              (lt_div_iff₀ hsqrt_pos).mp hmin_cond.1
            have h2 : 2 * (kmax : ℝ) - (n : ℝ) ≤ 0 := by
              have := (div_le_iff₀ hsqrt_pos).mp hmax_cond.2
              linarith
            linarith
          have hcast : (Kset.card : ℝ) ≤ ((kmax - kmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
          rw [Nat.cast_sub hk_le] at hcast
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
      rw [hpart]
      calc ∑ k ∈ Kset, (Nat.choose n k : ℝ) / (2 : ℝ) ^ n
          ≤ ∑ _k ∈ Kset, (1 / Real.sqrt (n : ℝ)) :=
            Finset.sum_le_sum fun k _ => central_binom_le hn k
        _ = (Kset.card : ℝ) * (1 / Real.sqrt (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.sqrt (n : ℝ) / 200 + 1) * (1 / Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hKcard (by positivity)
        _ = 1 / 200 + 1 / Real.sqrt (n : ℝ) := by
            have hrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
            field_simp [hrt]
    have hcover : (∑ s, if G s ≤ 0 then U.pmf s else 0) ≤
        (∑ s, if -20 ≤ G s ∧ G s ≤ -(1 / 100 : ℝ) then U.pmf s else 0) +
        (∑ s, if G s < -20 then U.pmf s else 0) +
        (∑ s, if -(1 / 100 : ℝ) < G s ∧ G s ≤ 0 then U.pmf s else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have hnn : ∀ P : Prop, [Decidable P] → 0 ≤ if P then U.pmf s else 0 := fun P _ => by
        split_ifs; exact U.nonneg s; exact le_rfl
      by_cases h0 : G s ≤ 0
      · rw [ite_eq_left h0]
        by_cases h1 : G s < -20
        · rw [ite_eq_left h1]
          linarith [hnn (-20 ≤ G s ∧ G s ≤ -(1 / 100 : ℝ)), hnn (-(1 / 100 : ℝ) < G s ∧ G s ≤ 0)]
        · push Not at h1
          by_cases h2 : G s ≤ -(1 / 100 : ℝ)
          · rw [ite_eq_left ⟨h1, h2⟩]
            linarith [hnn (G s < -20), hnn (-(1 / 100 : ℝ) < G s ∧ G s ≤ 0)]
          · push Not at h2
            have h3 : (if -(1 / 100 : ℝ) < G s ∧ G s ≤ 0 then U.pmf s else 0) = U.pmf s :=
              ite_eq_left ⟨h2, h0⟩
            linarith [h3, hnn (-20 ≤ G s ∧ G s ≤ -(1 / 100 : ℝ)), hnn (G s < -20)]
      · rw [ite_eq_right h0]
        linarith [hnn (-20 ≤ G s ∧ G s ≤ -(1 / 100 : ℝ)), hnn (G s < -20), hnn (-(1 / 100 : ℝ) < G s ∧ G s ≤ 0)]
    linarith
  · -- Part 2: `P(0 ≤ G ≤ 3) ≥ P(G ≥ 0) - P(G > 3) ≥ 1/2 - 1/18`.
    have hgt3 : (∑ s, if G s > 3 then U.pmf s else 0) ≤ 1 / 18 := by
      calc (∑ s, if G s > 3 then U.pmf s else 0) ≤ 1 / (2 * (3 : ℝ) ^ 2) := htail (by norm_num)
        _ = 1 / 18 := by norm_num
    have hsplit : (∑ s, if 0 ≤ G s then U.pmf s else 0) ≤
        (∑ s, if 0 ≤ G s ∧ G s ≤ 3 then U.pmf s else 0) +
        (∑ s, if G s > 3 then U.pmf s else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases h0 : 0 ≤ G s
      · by_cases h3 : G s ≤ 3
        · simp [h0, h3, not_lt.mpr h3]
        · push Not at h3; simp [h0, h3, not_le.mpr h3]
      · rw [if_neg h0]
        have hnn1 : 0 ≤ if 0 ≤ G s ∧ G s ≤ 3 then U.pmf s else 0 := by split_ifs; exact U.nonneg s; exact le_rfl
        have hnn2 : 0 ≤ if G s > 3 then U.pmf s else 0 := by split_ifs; exact U.nonneg s; exact le_rfl
        linarith
    linarith

end CombinatoricsAndMoments

/-! ### Section 6: Type-Adaptive Wyner–Ziv Code Construction & Final Disproof -/

section AdaptiveCodeAndDisproof

/-- Global concavity tangent upper bound for `binaryEntropy`:
    for `x₀ ∈ (0, 1)` and `x ∈ [0, 1]`, `h₂(x) ≤ h₂(x₀) + h₂'(x₀) * (x - x₀)`. -/
private lemma binaryEntropy_le_tangent {x₀ x : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1)
    (hx_lo : 0 ≤ x) (hx_hi : x ≤ 1) :
    binaryEntropy x ≤ binaryEntropy x₀ + h2Deriv x₀ * (x - x₀) := by
  let H : ℝ → ℝ := fun t => binaryEntropy x₀ + h2Deriv x₀ * (t - x₀) - binaryEntropy t
  have hH0 : H x₀ = 0 := by dsimp [H]; ring
  have hcont : ContinuousOn H (Icc 0 1) :=
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub
      binaryEntropy_continuousOn
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt H (h2Deriv x₀ - h2Deriv t) t := by
    intro t ht
    have h1 : HasDerivAt (fun u => binaryEntropy x₀ + h2Deriv x₀ * (u - x₀)) (h2Deriv x₀) t := by
      have := (((hasDerivAt_id t).sub_const x₀).const_mul (h2Deriv x₀)).const_add (binaryEntropy x₀)
      simpa using this
    exact h1.sub (hasDerivAt_binaryEntropy' ht.1 ht.2)
  by_cases hle : x ≤ x₀
  · have hanti : AntitoneOn H (Icc 0 x₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x₀)
        (hcont.mono (Icc_subset_Icc_right hx1.le)) ?_ ?_
      · rw [interior_Icc]
        intro t ht
        exact (hderiv t ⟨ht.1, lt_trans ht.2 hx1⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hderiv t ⟨ht.1, lt_trans ht.2 hx1⟩).deriv]
        have := h2Deriv_strictAntiOn ⟨ht.1, lt_trans ht.2 hx1⟩ ⟨hx0, hx1⟩ ht.2
        linarith
    have := hanti ⟨hx_lo, hle⟩ ⟨hx0.le, le_rfl⟩ hle
    dsimp [H] at this hH0; linarith
  · push Not at hle
    have hmono : MonotoneOn H (Icc x₀ 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x₀ 1)
        (hcont.mono (Icc_subset_Icc_left hx0.le)) ?_ ?_
      · rw [interior_Icc]
        intro t ht
        exact (hderiv t ⟨lt_trans hx0 ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hderiv t ⟨lt_trans hx0 ht.1, ht.2⟩).deriv]
        have := h2Deriv_strictAntiOn ⟨hx0, hx1⟩ ⟨lt_trans hx0 ht.1, ht.2⟩ ht.1
        linarith
    have := hmono ⟨le_rfl, hx1.le⟩ ⟨hle.le, hx_hi⟩ hle.le
    dsimp [H] at this hH0; linarith

/-- Floor-rounding rate loss for binary entropy: for `0 < q ≤ 1/2` and `K * q ≥ 2`,
    letting `r = ⌊K * q⌋`, we have `r ≤ K` and
    `K * (1 - h₂(r / K)) ≤ K * (1 - h₂(q)) + h₂'(q / 2)`. -/
private lemma binaryEntropy_floor_gap {K : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hKq : 2 ≤ (K : ℝ) * q) :
    let r := Nat.floor ((K : ℝ) * q)
    r ≤ K ∧ (K : ℝ) * (1 - binaryEntropy ((r : ℝ) / K)) ≤
      (K : ℝ) * (1 - binaryEntropy q) + h2Deriv (q / 2) := by
  dsimp only
  set r := Nat.floor ((K : ℝ) * q)
  have hKpos : (0 : ℝ) < K := by
    by_contra h; push Not at h
    have hK0 : (K : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg K)
    rw [hK0, zero_mul] at hKq; linarith
  have hr_le_Kq : (r : ℝ) ≤ (K : ℝ) * q := Nat.floor_le (by positivity)
  have hr_gt : (K : ℝ) * q - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
  have hr_le_K : r ≤ K := by
    have : (r : ℝ) ≤ (K : ℝ) := by nlinarith
    exact_mod_cast this
  have hq2_le : q / 2 ≤ (r : ℝ) / K := by
    rw [div_le_div_iff₀ (by norm_num) hKpos]
    linarith
  have hrK_le_q : (r : ℝ) / K ≤ q := (div_le_iff₀ hKpos).mpr (by linarith)
  have hrK_pos : 0 < (r : ℝ) / K := lt_of_lt_of_le (by linarith) hq2_le
  have hrK_lt1 : (r : ℝ) / K < 1 := by linarith
  have htan := binaryEntropy_le_tangent hrK_pos hrK_lt1 hq0.le (by linarith)
  have hderiv_le : h2Deriv ((r : ℝ) / K) ≤ h2Deriv (q / 2) :=
    h2Deriv_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩ ⟨hrK_pos, hrK_lt1⟩ hq2_le
  have hdiff_nn : 0 ≤ q - (r : ℝ) / K := by linarith
  have hdiff_le : q - (r : ℝ) / K ≤ 1 / (K : ℝ) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hKpos]; linarith
  have hgap : binaryEntropy q - binaryEntropy ((r : ℝ) / K) ≤ h2Deriv (q / 2) / (K : ℝ) := by
    have h1 : h2Deriv ((r : ℝ) / K) * (q - (r : ℝ) / K) ≤ h2Deriv (q / 2) * (1 / (K : ℝ)) := by
      have hpos_d : 0 ≤ h2Deriv (q / 2) := (h2Deriv_pos (by linarith) (by linarith)).le
      calc h2Deriv ((r : ℝ) / K) * (q - (r : ℝ) / K)
          ≤ h2Deriv (q / 2) * (q - (r : ℝ) / K) := mul_le_mul_of_nonneg_right hderiv_le hdiff_nn
        _ ≤ h2Deriv (q / 2) * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left hdiff_le hpos_d
    rw [mul_one_div] at h1
    linarith
  refine ⟨hr_le_K, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hgap hKpos.le
  have hsimp : (K : ℝ) * (h2Deriv (q / 2) / (K : ℝ)) = h2Deriv (q / 2) := by
    field_simp [hKpos.ne']
  linarith

/-- Explicit size-bounded exact-radius sphere covering: for `K ≥ 1` and `r ≤ K`,
    there exists a deterministic covering codebook of size `L ≥ 1` with
    `log₂ L ≤ K * (1 - h₂(r / K)) + 2 * log₂ (K + 2)`. -/
private lemma sphere_covering_with_log_bound {K r : ℕ} (hK : 1 ≤ K) (hr : r ≤ K) :
    ∃ (L : ℕ) (C : Fin L → (Fin K → Bool)) (φ : (Fin K → Bool) → Fin L),
      0 < L ∧
      log2 (L : ℝ) ≤ (K : ℝ) * (1 - binaryEntropy ((r : ℝ) / K)) + 2 * log2 ((K : ℝ) + 2) ∧
      ∀ b : Fin K → Bool, hammingDist (C (φ b)) b = r := by
  have hch_pos : (0 : ℝ) < (Nat.choose K r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  let X : ℝ := ((K : ℝ) * Real.log 2 + 1) * (2 : ℝ) ^ K / (Nat.choose K r : ℝ)
  have hX_pos : 0 < X := div_pos (mul_pos (by nlinarith [log_two_pos]) (by positivity)) hch_pos
  let L : ℕ := Nat.floor X + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  have hL_gt : X < (L : ℝ) := by
    dsimp [L]; push_cast; exact Nat.lt_floor_add_one X
  have hcov : (2 : ℝ) ^ K * Real.exp (-((L : ℝ) * (Nat.choose K r : ℝ) / (2 : ℝ) ^ K)) < 1 := by
    have hexp_arg : (K : ℝ) * Real.log 2 + 1 < (L : ℝ) * (Nat.choose K r : ℝ) / (2 : ℝ) ^ K := by
      have h1 : X * (Nat.choose K r : ℝ) / (2 : ℝ) ^ K = (K : ℝ) * Real.log 2 + 1 := by
        dsimp [X]; field_simp [hch_pos.ne', (by positivity : (2 : ℝ) ^ K ≠ 0)]
      rw [← h1]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hL_gt hch_pos) (by positivity)
    have h2K : (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    calc (2 : ℝ) ^ K * Real.exp (-((L : ℝ) * (Nat.choose K r : ℝ) / (2 : ℝ) ^ K))
        = Real.exp ((K : ℝ) * Real.log 2) *
            Real.exp (-((L : ℝ) * (Nat.choose K r : ℝ) / (2 : ℝ) ^ K)) := by rw [h2K]
      _ = Real.exp ((K : ℝ) * Real.log 2 + -((L : ℝ) * (Nat.choose K r : ℝ) / (2 : ℝ) ^ K)) :=
            (Real.exp_add _ _).symm
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨C, φ, hφ⟩ := exact_radius_sphere_covering hcov
  refine ⟨L, C, φ, hL_pos, ?_, hφ⟩
  -- Upper bound `(L : ℝ) ≤ (K + 2)² * 2^(K * (1 - h₂(r/K)))`.
  have hL_le : (L : ℝ) ≤ X + 1 := by
    dsimp [L]; push_cast; linarith [Nat.floor_le hX_pos.le]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hbin := binom_ge_h2 hK hr
  have hpow_h2_pos : (0 : ℝ) < (2 : ℝ) ^ ((K : ℝ) * binaryEntropy ((r : ℝ) / K)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have h2K_div : (2 : ℝ) ^ K / (2 : ℝ) ^ ((K : ℝ) * binaryEntropy ((r : ℝ) / K)) =
      (2 : ℝ) ^ ((K : ℝ) * (1 - binaryEntropy ((r : ℝ) / K))) := by
    rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hX_le : X ≤ ((K : ℝ) * Real.log 2 + 1) * ((K : ℝ) + 1) *
      (2 : ℝ) ^ ((K : ℝ) * (1 - binaryEntropy ((r : ℝ) / K))) := by
    dsimp [X]
    have hdiv : (2 : ℝ) ^ K / (Nat.choose K r : ℝ) ≤
        ((K : ℝ) + 1) * (2 : ℝ) ^ ((K : ℝ) * (1 - binaryEntropy ((r : ℝ) / K))) := by
      rw [← h2K_div, div_le_iff₀ hch_pos]
      have h1 := mul_le_mul_of_nonneg_left hbin (by positivity : 0 ≤ (2 : ℝ) ^ K / (2 : ℝ) ^ ((K : ℝ) * binaryEntropy ((r : ℝ) / K)))
      have h2 : (2 : ℝ) ^ K / (2 : ℝ) ^ ((K : ℝ) * binaryEntropy ((r : ℝ) / K)) *
          ((2 : ℝ) ^ ((K : ℝ) * binaryEntropy ((r : ℝ) / K)) / ((K : ℝ) + 1)) =
          (2 : ℝ) ^ K / ((K : ℝ) + 1) := by
        field_simp [hpow_h2_pos.ne', (by positivity : (K : ℝ) + 1 ≠ 0)]
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (K : ℝ) + 1)
      have h4 : ((K : ℝ) + 1) * ((2 : ℝ) ^ K / ((K : ℝ) + 1)) = (2 : ℝ) ^ K := by
        field_simp [(by positivity : (K : ℝ) + 1 ≠ 0)]
      rw [h4] at h3
      linarith
    have hnn : 0 ≤ (K : ℝ) * Real.log 2 + 1 := by nlinarith [log_two_pos]
    calc ((K : ℝ) * Real.log 2 + 1) * (2 : ℝ) ^ K / (Nat.choose K r : ℝ)
        = ((K : ℝ) * Real.log 2 + 1) * ((2 : ℝ) ^ K / (Nat.choose K r : ℝ)) := by ring
      _ ≤ ((K : ℝ) * Real.log 2 + 1) * (((K : ℝ) + 1) * (2 : ℝ) ^ ((K : ℝ) * (1 - binaryEntropy ((r : ℝ) / K)))) :=
          mul_le_mul_of_nonneg_left hdiv hnn
      _ = ((K : ℝ) * Real.log 2 + 1) * ((K : ℝ) + 1) * (2 : ℝ) ^ ((K : ℝ) * (1 - binaryEntropy ((r : ℝ) / K))) := by ring
  have h1m_nn : 0 ≤ (K : ℝ) * (1 - binaryEntropy ((r : ℝ) / K)) := by
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hq0 : 0 ≤ (r : ℝ) / K := div_nonneg (Nat.cast_nonneg r) hKpos.le
    have hq1 : (r : ℝ) / K ≤ 1 := (div_le_one hKpos).mpr (Nat.cast_le.mpr hr)
    exact mul_nonneg hKpos.le (by linarith [InfoTheory.Known.binaryEntropy_le_one hq0 hq1])
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) * (1 - binaryEntropy ((r : ℝ) / K))) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ ≤ (2 : ℝ) ^ ((K : ℝ) * (1 - binaryEntropy ((r : ℝ) / K))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1m_nn
  have hL_bound : (L : ℝ) ≤ ((K : ℝ) + 2) ^ 2 * (2 : ℝ) ^ ((K : ℝ) * (1 - binaryEntropy ((r : ℝ) / K))) := by
    have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hcoef : ((K : ℝ) * Real.log 2 + 1) * ((K : ℝ) + 1) + 1 ≤ ((K : ℝ) + 2) ^ 2 := by
      have : (K : ℝ) * Real.log 2 ≤ (K : ℝ) := by nlinarith
      nlinarith
    nlinarith
  have hlog := log2_le_log2 (Nat.cast_pos.mpr hL_pos) hL_bound
  rw [log2_mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _), log2_pow, log2_two_rpow] at hlog
  push_cast at hlog
  linarith

/-- Elementary growth bound: `log₂ (n + 2) / √n → 0`, packaged quantitatively:
    for any `C > 0` and `ε > 0`, there exists `N ≥ 2` such that for all `n ≥ N`,
    `C * log₂ (n + 2) ≤ ε * √n`. -/
private lemma exists_nat_log2_le_sqrt {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, C * log2 ((n : ℝ) + 2) ≤ ε * Real.sqrt (n : ℝ) := by
  -- Use `Real.log (n + 2) = 4 * Real.log (√√(n + 2)) ≤ 4 * √√(n + 2) ≤ 8 * √√n` (for `n ≥ 2`).
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((8 * C / (ε * Real.log 2)) ^ 4)
  refine ⟨max 2 N0, le_max_left 2 N0, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 N0) hn
  have hn0 : N0 ≤ n := le_trans (le_max_right 2 N0) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h4rt : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr hrt
  have hlog_bound : Real.log ((n : ℝ) + 2) ≤ 8 * Real.sqrt (Real.sqrt (n : ℝ)) := by
    have hy : 0 < Real.sqrt (Real.sqrt ((n : ℝ) + 2)) := by positivity
    have hy4 : (Real.sqrt (Real.sqrt ((n : ℝ) + 2))) ^ 4 = (n : ℝ) + 2 := by
      calc (Real.sqrt (Real.sqrt ((n : ℝ) + 2))) ^ 4
          = ((Real.sqrt (Real.sqrt ((n : ℝ) + 2))) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt ((n : ℝ) + 2)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = (n : ℝ) + 2 := Real.sq_sqrt (by positivity)
    have hlog1 : Real.log ((n : ℝ) + 2) = 4 * Real.log (Real.sqrt (Real.sqrt ((n : ℝ) + 2))) := by
      conv_lhs => rw [← hy4]
      rw [Real.log_pow]; push_cast; ring
    have hlog2 : Real.log (Real.sqrt (Real.sqrt ((n : ℝ) + 2))) ≤ Real.sqrt (Real.sqrt ((n : ℝ) + 2)) := by
      linarith [Real.log_le_sub_one_of_pos hy]
    have hle2n : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hrt2 : Real.sqrt (Real.sqrt ((n : ℝ) + 2)) ≤ 2 * Real.sqrt (Real.sqrt (n : ℝ)) := by
      have h1 : Real.sqrt ((n : ℝ) + 2) ≤ 4 * Real.sqrt (n : ℝ) := by
        calc Real.sqrt ((n : ℝ) + 2) ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt hle2n
          _ ≤ Real.sqrt (16 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
          _ = 4 * Real.sqrt (n : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by
                rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]
      calc Real.sqrt (Real.sqrt ((n : ℝ) + 2)) ≤ Real.sqrt (4 * Real.sqrt (n : ℝ)) := Real.sqrt_le_sqrt h1
        _ = 2 * Real.sqrt (Real.sqrt (n : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]
    linarith
  have hgt : (8 * C / (ε * Real.log 2)) ^ 4 < (n : ℝ) :=
    lt_of_lt_of_le hN0 (by exact_mod_cast hn0)
  have h4rt_gt : 8 * C / (ε * Real.log 2) < Real.sqrt (Real.sqrt (n : ℝ)) := by
    have hnn : 0 ≤ 8 * C / (ε * Real.log 2) := by positivity
    have hsq : (8 * C / (ε * Real.log 2)) ^ 2 < Real.sqrt (n : ℝ) := by
      rw [Real.lt_sqrt (sq_nonneg _)]
      calc ((8 * C / (ε * Real.log 2)) ^ 2) ^ 2 = (8 * C / (ε * Real.log 2)) ^ 4 := by ring
        _ < (n : ℝ) := hgt
    rw [Real.lt_sqrt hnn]
    exact hsq
  have hmul : 8 * C / Real.log 2 < ε * Real.sqrt (Real.sqrt (n : ℝ)) := by
    have h1 := (div_lt_iff₀ (mul_pos hε log_two_pos)).mp h4rt_gt
    rw [div_lt_iff₀ log_two_pos]
    linarith
  have hsqrt_eq : Real.sqrt (n : ℝ) = Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) :=
    (Real.mul_self_sqrt hrt.le).symm
  unfold log2
  calc C * (Real.log ((n : ℝ) + 2) / Real.log 2)
      ≤ C * (8 * Real.sqrt (Real.sqrt (n : ℝ)) / Real.log 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_bound log_two_pos.le) hC.le
    _ = (8 * C / Real.log 2) * Real.sqrt (Real.sqrt (n : ℝ)) := by ring
    _ ≤ (ε * Real.sqrt (Real.sqrt (n : ℝ))) * Real.sqrt (Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hmul.le h4rt.le
    _ = ε * Real.sqrt (n : ℝ) := by rw [mul_assoc, ← hsqrt_eq]

/-- Conditional source factorization on `S^n = s`:
    for any `F : (Fin n → Fin 4 × Fin 3) → ℝ`,
    `∑ xy, (∏ i, srcP.pmf (xy i)) * F xy` splits as an exact average over `s : Fin n → Bool`,
    `b0 : Fin (N0 s) → Bool`, and `(b1, z1) : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool)`. -/
private lemma srcP_block_factorization (n : ℕ) (F : (Fin n → Fin 4 × Fin 3) → ℝ) :
    let N0 : (Fin n → Bool) → ℕ := fun s => (Finset.univ.filter (fun i : Fin n => s i = false)).card
    let N1 : (Fin n → Bool) → ℕ := fun s => (Finset.univ.filter (fun i : Fin n => s i = true)).card
    let e0 : (s : Fin n → Bool) → Fin (N0 s) ≃ {i : Fin n // s i = false} :=
      fun s => (Fintype.equivFinOfCardEq (Fintype.card_subtype _)).symm
    let e1 : (s : Fin n → Bool) → Fin (N1 s) ≃ {i : Fin n // s i = true} :=
      fun s => (Fintype.equivFinOfCardEq (Fintype.card_subtype _)).symm
    let recon : (s : Fin n → Bool) → (Fin (N0 s) → Bool) →
        ((Fin (N1 s) → Bool) × (Fin (N1 s) → Bool)) → (Fin n → Fin 4 × Fin 3) :=
      fun s b0 bz1 i =>
        if hs : s i = false then
          (mkX false (b0 ((e0 s).symm ⟨i, hs⟩)), 0)
        else
          have hs1 : s i = true := by cases h : s i <;> simp_all
          let j := (e1 s).symm ⟨i, hs1⟩
          (mkX true (bz1.1 j), mkY1 (xor (bz1.1 j) (bz1.2 j)))
    let PBZ : (m : ℕ) → ProbDist ((Fin m → Bool) × (Fin m → Bool)) := fun m =>
      (ProbDist.uniform : ProbDist (Fin m → Bool)).prod
        (bernProdDist (fun _ : Fin m => p0) (fun _ => p0_pos.le) (fun _ => by linarith [p0_lt_half]))
    (∑ xy : Fin n → Fin 4 × Fin 3, (∏ i : Fin n, srcP.pmf (xy i)) * F xy) =
      ∑ s : Fin n → Bool, (1 / (2 : ℝ) ^ n) *
        ∑ b0 : Fin (N0 s) → Bool, (1 / (2 : ℝ) ^ (N0 s)) *
          ∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool), (PBZ (N1 s)).pmf bz1 *
            F (recon s b0 bz1) := by
  classical
  dsimp only
  set N0 : (Fin n → Bool) → ℕ := fun s => (Finset.univ.filter (fun i : Fin n => s i = false)).card
  set N1 : (Fin n → Bool) → ℕ := fun s => (Finset.univ.filter (fun i : Fin n => s i = true)).card
  set e0 : (s : Fin n → Bool) → Fin (N0 s) ≃ {i : Fin n // s i = false} :=
    fun s => (Fintype.equivFinOfCardEq (Fintype.card_subtype _)).symm
  set e1 : (s : Fin n → Bool) → Fin (N1 s) ≃ {i : Fin n // s i = true} :=
    fun s => (Fintype.equivFinOfCardEq (Fintype.card_subtype _)).symm
  set recon : (s : Fin n → Bool) → (Fin (N0 s) → Bool) →
      ((Fin (N1 s) → Bool) × (Fin (N1 s) → Bool)) → (Fin n → Fin 4 × Fin 3) :=
    fun s b0 bz1 i =>
      if hs : s i = false then
        (mkX false (b0 ((e0 s).symm ⟨i, hs⟩)), 0)
      else
        have hs1 : s i = true := by cases h : s i <;> simp_all
        let j := (e1 s).symm ⟨i, hs1⟩
        (mkX true (bz1.1 j), mkY1 (xor (bz1.1 j) (bz1.2 j)))
  set PBZ : (m : ℕ) → ProbDist ((Fin m → Bool) × (Fin m → Bool)) := fun m =>
    (ProbDist.uniform : ProbDist (Fin m → Bool)).prod
      (bernProdDist (fun _ : Fin m => p0) (fun _ => p0_pos.le) (fun _ => by linarith [p0_lt_half]))
  -- Support of `srcP`: valid single-letter pairs `(x, y)`.
  let valid : Fin 4 × Fin 3 → Prop := fun xy =>
    (xS xy.1 = false ∧ xy.2 = 0) ∨ (xS xy.1 = true ∧ xy.2 ≠ 0)
  have hzero_of_not_valid : ∀ xy : Fin 4 × Fin 3, ¬ valid xy → srcP.pmf xy = 0 := by
    rintro ⟨x, y⟩ h
    fin_cases x <;> fin_cases y <;> simp [valid, xS, srcP, srcPmf] at h ⊢
  let Vset : Finset (Fin n → Fin 4 × Fin 3) := Finset.univ.filter (fun xy => ∀ i, valid (xy i))
  have hlhs_filter : (∑ xy : Fin n → Fin 4 × Fin 3, (∏ i : Fin n, srcP.pmf (xy i)) * F xy) =
      ∑ xy ∈ Vset, (∏ i : Fin n, srcP.pmf (xy i)) * F xy := by
    symm
    refine Finset.sum_subset (Finset.subset_univ Vset) fun xy _ hnot => ?_
    simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (hzero_of_not_valid (xy i₀) hi₀), zero_mul]
  -- Define the sigma type of `(s, b0, bz1)` and show `recon` gives a bijection onto `Vset`.
  let Ω := Σ s : Fin n → Bool, (Fin (N0 s) → Bool) × ((Fin (N1 s) → Bool) × (Fin (N1 s) → Bool))
  have hrhs_sigma :
      (∑ s : Fin n → Bool, (1 / (2 : ℝ) ^ n) *
        ∑ b0 : Fin (N0 s) → Bool, (1 / (2 : ℝ) ^ (N0 s)) *
          ∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool), (PBZ (N1 s)).pmf bz1 *
            F (recon s b0 bz1)) =
      ∑ ω : Ω, ((1 / (2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ (N0 ω.1)) * (PBZ (N1 ω.1)).pmf ω.2.2) *
        F (recon ω.1 ω.2.1 ω.2.2) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun bz1 _ => by ring
  -- Probability identity for every `ω : Ω`.
  have hpmf_eq : ∀ (s : Fin n → Bool) (b0 : Fin (N0 s) → Bool)
      (bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool)),
      (∏ i : Fin n, srcP.pmf (recon s b0 bz1 i)) =
        (1 / (2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ (N0 s)) * (PBZ (N1 s)).pmf bz1 := by
    intro s b0 bz1
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => s i = false))
        (Finset.univ.filter (fun i : Fin n => s i = true)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases h2
    have hunion : Finset.univ.filter (fun i : Fin n => s i = false) ∪
        Finset.univ.filter (fun i : Fin n => s i = true) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases s i <;> simp
    have hNsum : N0 s + N1 s = n := by
      dsimp [N0, N1]
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at this
      exact this.symm
    rw [← hunion, Finset.prod_union hdisj]
    have hprod0 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => s i = false),
        srcP.pmf (recon s b0 bz1 i) = (1 / 4 : ℝ) ^ (N0 s) := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin n => s i = false),
          srcP.pmf (recon s b0 bz1 i) = 1 / 4 := by
        intro i hi
        have hs : s i = false := (Finset.mem_filter.mp hi).2
        dsimp [recon]; rw [dif_pos hs]
        cases b0 ((e0 s).symm ⟨i, hs⟩) <;> simp [mkX, srcP, srcPmf]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    have hprod1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => s i = true),
        srcP.pmf (recon s b0 bz1 i) =
        (1 / 4 : ℝ) ^ (N1 s) * ∏ j : Fin (N1 s), (if bz1.2 j then p0 else 1 - p0) := by
      have hrew : ∏ i ∈ Finset.univ.filter (fun i : Fin n => s i = true),
          srcP.pmf (recon s b0 bz1 i) =
          ∏ j : Fin (N1 s), srcP.pmf (recon s b0 bz1 (e1 s j).1) := by
        symm
        refine Finset.prod_bij (fun (j : Fin (N1 s)) _ => (e1 s j).1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j _; simp [(e1 s j).2]
        · intro j₁ _ j₂ _ h; exact (e1 s).injective (Subtype.ext h)
        · intro i hi
          have hs1 : s i = true := (Finset.mem_filter.mp hi).2
          exact ⟨(e1 s).symm ⟨i, hs1⟩, Finset.mem_univ _, by simp⟩
      rw [hrew]
      have hterm : ∀ j : Fin (N1 s),
          srcP.pmf (recon s b0 bz1 (e1 s j).1) = (1 / 4 : ℝ) * (if bz1.2 j then p0 else 1 - p0) := by
        intro j
        have hs1 : s (e1 s j).1 = true := (e1 s j).2
        have hs0 : ¬ (s (e1 s j).1 = false) := by rw [hs1]; decide
        dsimp [recon]; rw [dif_neg hs0]
        have hidx : (e1 s).symm ⟨(e1 s j).1, hs1⟩ = j := by
          have : (⟨(e1 s j).1, hs1⟩ : {i : Fin n // s i = true}) = e1 s j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        rw [hidx]
        cases bz1.1 j <;> cases bz1.2 j <;> simp [mkX, mkY1, srcP, srcPmf] <;> ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod0, hprod1]
    have hPBZ : (PBZ (N1 s)).pmf bz1 =
        (1 / (2 : ℝ) ^ (N1 s)) * ∏ j : Fin (N1 s), (if bz1.2 j then p0 else 1 - p0) := by
      change ((ProbDist.uniform : ProbDist (Fin (N1 s) → Bool)).pmf bz1.1) *
        (∏ j : Fin (N1 s), (ProbDist.bernoulli p0 _ _).pmf (bz1.2 j)) = _
      simp [ProbDist.uniform, ProbDist.bernoulli]
    rw [hPBZ]
    have hpow4 : ∀ k : ℕ, (1 / 4 : ℝ) ^ k = (1 / (2 : ℝ) ^ k) * (1 / (2 : ℝ) ^ k) := fun k => by
      rw [one_div_pow, one_div_mul_one_div, ← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hpow4 (N0 s), hpow4 (N1 s), ← hNsum, pow_add]
    ring
  rw [hlhs_filter, hrhs_sigma]
  symm
  refine Finset.sum_bij (fun (ω : Ω) _ => recon ω.1 ω.2.1 ω.2.2) ?_ ?_ ?_ ?_
  · intro ⟨s, b0, bz1⟩ _
    simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    dsimp [recon]
    by_cases hs : s i = false
    · rw [dif_pos hs]; left
      cases b0 ((e0 s).symm ⟨i, hs⟩) <;> simp [mkX, xS]
    · rw [dif_neg hs]; right
      have hs1 : s i = true := by cases h : s i <;> simp_all
      cases bz1.1 ((e1 s).symm ⟨i, hs1⟩) <;> cases bz1.2 ((e1 s).symm ⟨i, hs1⟩) <;>
        simp [mkX, mkY1, xS]
  · intro ⟨s₁, b0₁, bz1₁⟩ _ ⟨s₂, b0₂, bz1₂⟩ _ heq
    have hs_eq : s₁ = s₂ := by
      funext i
      have hi := congrFun heq i
      have hfst := congrArg (fun p : Fin 4 × Fin 3 => xS p.1) hi
      have h1 : xS (recon s₁ b0₁ bz1₁ i).1 = s₁ i := by
        dsimp [recon]; by_cases h : s₁ i = false
        · rw [dite_eq_left h, h]; cases b0₁ _ <;> simp [mkX, xS]
        · rw [dite_eq_right h]; have h' : s₁ i = true := by cases hh : s₁ i <;> simp_all
          trans true
          · cases bz1₁.1 _ <;> simp [mkX, xS]
          · exact h'.symm
      have h2 : xS (recon s₂ b0₂ bz1₂ i).1 = s₂ i := by
        dsimp [recon]; by_cases h : s₂ i = false
        · rw [dite_eq_left h, h]; cases b0₂ _ <;> simp [mkX, xS]
        · rw [dite_eq_right h]; have h' : s₂ i = true := by cases hh : s₂ i <;> simp_all
          trans true
          · cases bz1₂.1 _ <;> simp [mkX, xS]
          · exact h'.symm
      rw [← h1, ← h2, hfst]
    subst hs_eq
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext j
      let i := (e0 s₁ j).1
      have hs : s₁ i = false := (e0 s₁ j).2
      have hi := congrArg (fun p : Fin 4 × Fin 3 => xB p.1) (congrFun heq i)
      dsimp [recon] at hi
      rw [dif_pos hs, dif_pos hs] at hi
      have hidx : (e0 s₁).symm ⟨i, hs⟩ = j := by
        have : (⟨i, hs⟩ : {k : Fin n // s₁ k = false}) = e0 s₁ j := Subtype.ext rfl
        rw [this, Equiv.symm_apply_apply]
      rw [hidx] at hi
      cases hb1 : b0₁ j <;> cases hb2 : b0₂ j <;> simp [hb1, hb2, mkX, xB] at hi ⊢
    · funext j
      let i := (e1 s₁ j).1
      have hs1 : s₁ i = true := (e1 s₁ j).2
      have hs0 : ¬ (s₁ i = false) := by rw [hs1]; decide
      have hi := congrArg (fun p : Fin 4 × Fin 3 => xB p.1) (congrFun heq i)
      dsimp [recon] at hi
      rw [dif_neg hs0, dif_neg hs0] at hi
      have hidx : (e1 s₁).symm ⟨i, hs1⟩ = j := by
        have : (⟨i, hs1⟩ : {k : Fin n // s₁ k = true}) = e1 s₁ j := Subtype.ext rfl
        rw [this, Equiv.symm_apply_apply]
      rw [hidx] at hi
      cases hb1 : bz1₁.1 j <;> cases hb2 : bz1₂.1 j <;> simp [hb1, hb2, mkX, xB] at hi ⊢
    · funext j
      let i := (e1 s₁ j).1
      have hs1 : s₁ i = true := (e1 s₁ j).2
      have hs0 : ¬ (s₁ i = false) := by rw [hs1]; decide
      have hib := congrArg (fun p : Fin 4 × Fin 3 => xB p.1) (congrFun heq i)
      have hiy := congrArg (fun p : Fin 4 × Fin 3 => yBit p.2) (congrFun heq i)
      dsimp [recon] at hib hiy
      rw [dif_neg hs0, dif_neg hs0] at hib hiy
      have hidx : (e1 s₁).symm ⟨i, hs1⟩ = j := by
        have : (⟨i, hs1⟩ : {k : Fin n // s₁ k = true}) = e1 s₁ j := Subtype.ext rfl
        rw [this, Equiv.symm_apply_apply]
      rw [hidx] at hib hiy
      cases hb1 : bz1₁.1 j <;> cases hb2 : bz1₂.1 j <;>
        cases hz1 : bz1₁.2 j <;> cases hz2 : bz1₂.2 j <;>
        simp [hb1, hb2, hz1, hz2, mkX, mkY1, xB, yBit] at hib hiy ⊢
  · intro xy hxy
    simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    let s : Fin n → Bool := fun i => xS (xy i).1
    let b0 : Fin (N0 s) → Bool := fun j => xB (xy (e0 s j).1).1
    let b1 : Fin (N1 s) → Bool := fun j => xB (xy (e1 s j).1).1
    let z1 : Fin (N1 s) → Bool := fun j => xor (xB (xy (e1 s j).1).1) (yBit (xy (e1 s j).1).2)
    refine ⟨⟨s, b0, (b1, z1)⟩, Finset.mem_univ _, ?_⟩
    funext i
    dsimp [recon]
    by_cases hs : s i = false
    · rw [dif_pos hs]
      have he : (e0 s ((e0 s).symm ⟨i, hs⟩)).1 = i := by simp
      dsimp [b0]; rw [he]
      have hv := hxy i
      rcases hv with ⟨_, hy0⟩ | ⟨ht, _⟩
      · have hx : mkX false (xB (xy i).1) = (xy i).1 := by
          have hs' : xS (xy i).1 = false := hs
          generalize (xy i).1 = x at hs' ⊢
          fin_cases x <;> simp [xS, xB, mkX] at hs' ⊢
        exact Prod.ext hx hy0.symm
      · exfalso; change xS (xy i).1 = false at hs; rw [ht] at hs; cases hs
    · rw [dite_eq_right hs]
      have hs1 : s i = true := by cases h : s i <;> simp_all
      have he : (e1 s ((e1 s).symm ⟨i, hs1⟩)).1 = i := by simp
      dsimp [b1, z1]; rw [he]
      have hv := hxy i
      rcases hv with ⟨hf, _⟩ | ⟨_, hyne⟩
      · exfalso; change xS (xy i).1 = true at hs1; rw [hf] at hs1; cases hs1
      · have hx : mkX true (xB (xy i).1) = (xy i).1 := by
          have hs' : xS (xy i).1 = true := hs1
          generalize (xy i).1 = x at hs' ⊢
          fin_cases x <;> simp [xS, xB, mkX] at hs' ⊢
        have hy : mkY1 (xor (xB (xy i).1) (xor (xB (xy i).1) (yBit (xy i).2))) = (xy i).2 := by
          rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
          generalize (xy i).2 = y at hyne ⊢
          fin_cases y <;> simp [yBit, mkY1] at hyne ⊢
        exact Prod.ext hx hy
  · intro ⟨s, b0, bz1⟩ _
    rw [hpmf_eq s b0 bz1]

set_option maxHeartbeats 800000 in
/-- **Main Achievability Result (Beating `R_WZ(D0)` at `ε = 1 / 2`):**
    There exists `N > 0` such that for all `n ≥ N`,
    `wynerZivFiniteRate srcP srcD n D0 (1 / 2) ≤ lamStar / 8 - (tau / 400) / √n`. -/
private theorem adaptive_code_beats_half :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      wynerZivFiniteRate srcP srcD n D0 (1 / 2) ≤ lamStar / 8 - (tau / 400) / Real.sqrt (n : ℝ) := by
  classical
  set cRate : ℝ := tau / 400
  have hcRate_pos : 0 < cRate := by dsimp [cRate]; linarith [tau_pos]
  have hr0_pos : 0 < r0Minus := by
    rw [r0Minus_eq]; exact mul_pos (by linarith [lamStar_gt_half]) (by linarith [d0Minus_lt_three_fifths])
  have h1md_pos : 0 < 1 - d0Minus := by linarith [d0Minus_lt_three_fifths]
  have hB0_pos : 0 < h2Deriv (p0Minus / 2) := h2Deriv_pos (by linarith [p0Minus_pos]) (by linarith [p0Minus_lt_half])
  have hB1_pos : 0 < h2Deriv (dc / 2) := h2Deriv_pos (by linarith [dc_pos]) (by linarith [dc_lt_half])
  have hconv_lt_half : binaryConv p0 dc < 1 / 2 := by
    have := one_sub_two_binaryConv_p0 dc
    have : 0 < gam * (1 - 2 * dc) := mul_pos gam_pos (by linarith [dc_lt_half])
    linarith
  have hconv_pos : 0 < binaryConv p0 dc := by rw [binaryConv_p0_eq]; nlinarith [p0_pos, gam_pos, dc_pos]
  have hlam_w0 : lam1 * w0 = lamStar := by unfold w0; field_simp [lam1_pos.ne']
  have hlam_w0_1md : lam1 * (w0 * (1 - d0Minus)) = r0Minus := by
    rw [r0Minus_eq, ← hlam_w0]; ring
  -- Collect finitely many asymptotic thresholds for `n`.
  -- Threshold 1: `log₂(n + 2)` negligible vs `√n`.
  let Clog : ℝ := 10 + 4 + h2Deriv (p0Minus / 2) + h2Deriv (dc / 2) + r0Minus + h2Deriv (binaryConv p0 dc) + 20
  have hClog_pos : 0 < Clog := by
    dsimp [Clog]; linarith [hB0_pos, hB1_pos, hr0_pos, h2Deriv_conv_dc_pos]
  let ε_slack : ℝ := min (tau / 1000) (sigB / 10)
  have hε_slack_pos : 0 < ε_slack := lt_min (by linarith [tau_pos]) (by linarith [sigB_pos])
  obtain ⟨N_log, hN_log2, hlog_small⟩ := exists_nat_log2_le_sqrt hClog_pos hε_slack_pos
  -- Threshold 2: `√n` large enough for all linear-vs-√n inequalities.
  let Rbig : ℝ := max 10000
    (max (40 / (1 / 2 - binaryConv p0 dc))
      (max (40 * tau / (h2Deriv (binaryConv p0 dc) * (1 / 2 - binaryConv p0 dc)))
        (max (100 * cRate / (lamStar / 8))
          (max (200 / p0Minus) (200 / dc)))))
  obtain ⟨N_rt, hN_rt⟩ := exists_nat_gt (Rbig ^ 2)
  let N_all : ℕ := max (max N_log N_rt) 1000000
  refine ⟨N_all, by omega, fun n hn => ?_⟩
  have hn_log : N_log ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_rt : N_rt ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_mil : 1000000 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_gt_Rbig : Rbig < Real.sqrt (n : ℝ) := by
    have h1 : Rbig ^ 2 < (n : ℝ) := lt_of_lt_of_le hN_rt (by exact_mod_cast hn_rt)
    have hRnn : 0 ≤ Rbig := le_trans (by norm_num) (le_max_left _ _)
    exact (Real.lt_sqrt hRnn).mpr h1
  have hsqrt_gt_1000 : (1000 : ℝ) < Real.sqrt (n : ℝ) :=
    lt_of_le_of_lt (le_trans (by norm_num) (le_max_left _ _)) hsqrt_gt_Rbig
  have hlog_n : Clog * log2 ((n : ℝ) + 2) ≤ ε_slack * Real.sqrt (n : ℝ) := hlog_small n hn_log
  have hlog2_n2_ge1 : (1 : ℝ) ≤ log2 ((n : ℝ) + 2) := by
    rw [← log2_two]; exact log2_le_log2 (by norm_num) (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 2 ≤ n)])
  -- Message set size `Mn = ⌊2^(n * (lamStar / 8) - cRate * √n)⌋`.
  set expM : ℝ := (n : ℝ) * (lamStar / 8) - cRate * Real.sqrt (n : ℝ)
  have hexpM_ge : (10 : ℝ) ≤ expM := by
    have hc1 : 100 * cRate / (lamStar / 8) < Real.sqrt (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hsqrt_gt_Rbig
    have h1 : cRate * Real.sqrt (n : ℝ) ≤ (n : ℝ) * (lamStar / 8) / 100 := by
      have hlt : 100 * cRate < Real.sqrt (n : ℝ) * (lamStar / 8) :=
        (div_lt_iff₀ (by linarith [lamStar_gt_half])).mp hc1
      have hmul := mul_lt_mul_of_pos_right hlt hsqrt_pos
      have hsq : Real.sqrt (n : ℝ) * (lamStar / 8) * Real.sqrt (n : ℝ) = (n : ℝ) * (lamStar / 8) := by
        rw [mul_right_comm, Real.mul_self_sqrt hn_pos.le]
      linarith
    have h2 : (n : ℝ) * (lamStar / 8) ≥ 1000000 * (1 / 16) := by
      have hn' : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_mil
      nlinarith [lamStar_gt_half]
    dsimp [expM]; linarith
  set Mn : ℕ := Nat.floor ((2 : ℝ) ^ expM)
  have h2expM_ge : (2 : ℝ) ^ (10 : ℝ) ≤ (2 : ℝ) ^ expM :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexpM_ge
  have hMn_pos : 0 < Mn := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ expM := by
      calc (1 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ expM := h2expM_ge
    exact Nat.floor_pos.mpr this
  have hMn_le : (Mn : ℝ) ≤ (2 : ℝ) ^ expM := Nat.floor_le (by positivity)
  have hMn_ge : (2 : ℝ) ^ (expM - 1) ≤ (Mn : ℝ) := by
    have hfl : (2 : ℝ) ^ expM - 1 < (Mn : ℝ) := Nat.sub_one_lt_floor _
    have hhalf : (2 : ℝ) ^ (expM - 1) = (2 : ℝ) ^ expM / 2 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [hhalf]
    have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ expM := by
      calc (2 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ expM := h2expM_ge
    linarith
  have hlog2_Mn_ge : expM - 1 ≤ log2 (Mn : ℝ) := by
    have h := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hMn_ge
    rwa [log2_two_rpow] at h
  have hlog2_Mn_le : log2 (Mn : ℝ) ≤ expM := by
    have h := log2_le_log2 (Nat.cast_pos.mpr hMn_pos) hMn_le
    rwa [log2_two_rpow] at h
  -- Set up the conditioning notation matching `srcP_block_factorization`.
  let N0 : (Fin n → Bool) → ℕ := fun s => (Finset.univ.filter (fun i : Fin n => s i = false)).card
  let N1 : (Fin n → Bool) → ℕ := fun s => (Finset.univ.filter (fun i : Fin n => s i = true)).card
  let G : (Fin n → Bool) → ℝ := fun s => (2 * (N0 s : ℝ) - (n : ℝ)) / Real.sqrt (n : ℝ)
  let e0 : (s : Fin n → Bool) → Fin (N0 s) ≃ {i : Fin n // s i = false} :=
    fun s => (Fintype.equivFinOfCardEq (Fintype.card_subtype _)).symm
  let e1 : (s : Fin n → Bool) → Fin (N1 s) ≃ {i : Fin n // s i = true} :=
    fun s => (Fintype.equivFinOfCardEq (Fintype.card_subtype _)).symm
  let recon : (s : Fin n → Bool) → (Fin (N0 s) → Bool) →
      ((Fin (N1 s) → Bool) × (Fin (N1 s) → Bool)) → (Fin n → Fin 4 × Fin 3) :=
    fun s b0 bz1 i =>
      if hs : s i = false then
        (mkX false (b0 ((e0 s).symm ⟨i, hs⟩)), 0)
      else
        have hs1 : s i = true := by cases h : s i <;> simp_all
        let j := (e1 s).symm ⟨i, hs1⟩
        (mkX true (bz1.1 j), mkY1 (xor (bz1.1 j) (bz1.2 j)))
  let PBZ : (m : ℕ) → ProbDist ((Fin m → Bool) × (Fin m → Bool)) := fun m =>
    (ProbDist.uniform : ProbDist (Fin m → Bool)).prod
      (bernProdDist (fun _ : Fin m => p0) (fun _ => p0_pos.le) (fun _ => by linarith [p0_lt_half]))
  have hN0_add_N1 : ∀ s, N0 s + N1 s = n := fun s => by
    dsimp [N0, N1]
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => s i = false))
        (Finset.univ.filter (fun i : Fin n => s i = true)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; rw [h1] at h2; cases h2
    have hunion : Finset.univ.filter (fun i : Fin n => s i = false) ∪
        Finset.univ.filter (fun i : Fin n => s i = true) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases s i <;> simp
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hN0_eq : ∀ s, (N0 s : ℝ) = (n : ℝ) / 2 + Real.sqrt (n : ℝ) * G s / 2 := fun s => by
    dsimp [G]; field_simp [hsqrt_pos.ne']; ring
  have hN1_eq : ∀ s, (N1 s : ℝ) = (n : ℝ) / 2 - Real.sqrt (n : ℝ) * G s / 2 := fun s => by
    have h : (N0 s : ℝ) + (N1 s : ℝ) = (n : ℝ) := by exact_mod_cast hN0_add_N1 s
    linarith [hN0_eq s]
  -- Algebraic key identity: `lamStar * N0 + lam1 * (p0 + C0) * N1 - (n * (lamStar / 8) + lam1 * n * D0) = tau * √n * G`.
  have hlin_ident : ∀ s, lamStar * (N0 s : ℝ) + lam1 * (p0 + C0) * (N1 s : ℝ) -
      ((n : ℝ) * (lamStar / 8) + lam1 * (n : ℝ) * D0) = tau * Real.sqrt (n : ℝ) * G s := fun s => by
    have h1 := rwz_identity
    have h2 := tau_identity
    rw [hN0_eq s, hN1_eq s]
    have hrew : lamStar * ((n : ℝ) / 2 + Real.sqrt (n : ℝ) * G s / 2) +
        lam1 * (p0 + C0) * ((n : ℝ) / 2 - Real.sqrt (n : ℝ) * G s / 2) -
        ((n : ℝ) * (lamStar / 8) + lam1 * (n : ℝ) * D0) =
        (n : ℝ) * ((lamStar + lam1 * (p0 + C0)) / 2 - lam1 * D0 - lamStar / 8) +
        Real.sqrt (n : ℝ) * G s * ((lamStar - lam1 * (p0 + C0)) / 2) := by ring
    rw [hrew, h1, h2]; ring
  -- Construct conditional codes `(enc_s, dec_s)` for EVERY `s : Fin n → Bool`, proving:
  -- 1. If `0 ≤ G s ∧ G s ≤ 3`, Mode A achieves conditional excess-distortion prob `≤ 1 - 55 / 1000`.
  -- 2. If `-20 ≤ G s ∧ G s ≤ -1/100`, Mode B achieves conditional excess-distortion prob `≤ 12 / 1000`.
  -- 3. Otherwise, trivial code with excess-distortion prob `≤ 1`.
  have hcond_code : ∀ s : Fin n → Bool,
      ∃ (enc_s : (Fin n → Fin 4) → Fin Mn) (dec_s : Fin Mn → (Fin n → Fin 3) → Fin n → Fin 3),
        let condExcess : ℝ :=
          ∑ b0 : Fin (N0 s) → Bool, (1 / (2 : ℝ) ^ (N0 s)) *
            ∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool), (PBZ (N1 s)).pmf bz1 *
              if ((1 / (n : ℝ)) * ∑ i : Fin n,
                srcD.dist (recon s b0 bz1 i).1
                  (dec_s (enc_s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) i)) > D0
              then (1 : ℝ) else 0
        condExcess ≤
          if -20 ≤ G s ∧ G s ≤ -(1 / 100 : ℝ) then 12 / 1000
          else if 0 ≤ G s ∧ G s ≤ 3 then 1 - 55 / 1000
          else 1 := by
    intro s
    -- Helper to extract `b0 : Fin (N0 s) → Bool` from `x : Fin n → Fin 4`.
    let getB0 : (Fin n → Fin 4) → (Fin (N0 s) → Bool) := fun x j => xB (x (e0 s j).1)
    let getB1 : (Fin n → Fin 4) → (Fin (N1 s) → Bool) := fun x j => xB (x (e1 s j).1)
    let getY1 : (Fin n → Fin 3) → (Fin (N1 s) → Bool) := fun y j => yBit (y (e1 s j).1)
    have hgetB0 : ∀ b0 bz1, getB0 (fun j => (recon s b0 bz1 j).1) = b0 := fun b0 bz1 => by
      funext j; dsimp [getB0, recon]
      have hs : s (e0 s j).1 = false := (e0 s j).2
      rw [dif_pos hs]
      have hidx : (e0 s).symm ⟨(e0 s j).1, hs⟩ = j := by
        have : (⟨(e0 s j).1, hs⟩ : {k : Fin n // s k = false}) = e0 s j := Subtype.ext rfl
        rw [this, Equiv.symm_apply_apply]
      rw [hidx]; cases b0 j <;> simp [mkX, xB]
    have hgetB1 : ∀ b0 bz1, getB1 (fun j => (recon s b0 bz1 j).1) = bz1.1 := fun b0 bz1 => by
      funext j; dsimp [getB1, recon]
      have hs1 : s (e1 s j).1 = true := (e1 s j).2
      have hs0 : ¬ (s (e1 s j).1 = false) := by rw [hs1]; decide
      rw [dif_neg hs0]
      have hidx : (e1 s).symm ⟨(e1 s j).1, hs1⟩ = j := by
        have : (⟨(e1 s j).1, hs1⟩ : {k : Fin n // s k = true}) = e1 s j := Subtype.ext rfl
        rw [this, Equiv.symm_apply_apply]
      rw [hidx]; cases bz1.1 j <;> simp [mkX, xB]
    have hgetY1 : ∀ b0 bz1, getY1 (fun j => (recon s b0 bz1 j).2) = (fun j => xor (bz1.1 j) (bz1.2 j)) :=
      fun b0 bz1 => by
        funext j; dsimp [getY1, recon]
        have hs1 : s (e1 s j).1 = true := (e1 s j).2
        have hs0 : ¬ (s (e1 s j).1 = false) := by rw [hs1]; decide
        rw [dif_neg hs0]
        have hidx : (e1 s).symm ⟨(e1 s j).1, hs1⟩ = j := by
          have : (⟨(e1 s j).1, hs1⟩ : {k : Fin n // s k = true}) = e1 s j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        rw [hidx]; cases xor (bz1.1 j) (bz1.2 j) <;> simp [mkY1, yBit]
    -- Helper: split total block distortion into `I0` sum + `I1` sum.
    have hdist_split_block : ∀ (b0 : Fin (N0 s) → Bool) (bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool))
        (xhat : Fin n → Fin 3),
        (∑ i : Fin n, srcD.dist (recon s b0 bz1 i).1 (xhat i)) =
        (∑ j : Fin (N0 s), w0 * d0Unscaled (b0 j) (xhat (e0 s j).1)) +
        (∑ j : Fin (N1 s), (C0 + d1Unscaled (bz1.1 j) (xhat (e1 s j).1))) := by
      intro b0 bz1 xhat
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => s i = false))
          (Finset.univ.filter (fun i : Fin n => s i = true)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; rw [h1] at h2; cases h2
      have hunion : Finset.univ.filter (fun i : Fin n => s i = false) ∪
          Finset.univ.filter (fun i : Fin n => s i = true) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases s i <;> simp
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · symm
        refine Finset.sum_bij (fun (j : Fin (N0 s)) _ => (e0 s j).1)
          (fun j _ => by simp [(e0 s j).2])
          (fun j₁ _ j₂ _ h => (e0 s).injective (Subtype.ext h))
          (fun i hi => ⟨(e0 s).symm ⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by simp⟩)
          (fun j _ => ?_)
        have hs : s (e0 s j).1 = false := (e0 s j).2
        dsimp [recon]; rw [dite_eq_left hs]
        have hidx : (e0 s).symm ⟨(e0 s j).1, hs⟩ = j := by
          have : (⟨(e0 s j).1, hs⟩ : {k : Fin n // s k = false}) = e0 s j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        rw [hidx]; cases b0 j <;> simp [srcD, srcDistFun, mkX, xS, xB]
      · symm
        refine Finset.sum_bij (fun (j : Fin (N1 s)) _ => (e1 s j).1)
          (fun j _ => by simp [(e1 s j).2])
          (fun j₁ _ j₂ _ h => (e1 s).injective (Subtype.ext h))
          (fun i hi => ⟨(e1 s).symm ⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by simp⟩)
          (fun j _ => ?_)
        have hs1 : s (e1 s j).1 = true := (e1 s j).2
        have hs0 : ¬ (s (e1 s j).1 = false) := by rw [hs1]; decide
        dsimp [recon]; rw [dite_eq_right hs0]
        have hidx : (e1 s).symm ⟨(e1 s j).1, hs1⟩ = j := by
          have : (⟨(e1 s j).1, hs1⟩ : {k : Fin n // s k = true}) = e1 s j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        rw [hidx]; cases bz1.1 j <;> simp [srcD, srcDistFun, mkX, xS, xB]
    -- Helper: distortion of `d0Unscaled` when outputting `c : Fin K0 → Bool` on first `K0` coords and `2` on rest.
    have hd0_code : ∀ (K0 : ℕ) (hK0 : K0 ≤ N0 s) (c : Fin K0 → Bool) (b0 : Fin (N0 s) → Bool),
        let out0 : Fin (N0 s) → Fin 3 := fun j =>
          if hj : j.val < K0 then (if c ⟨j.val, hj⟩ then 1 else 0) else 2
        (∑ j : Fin (N0 s), w0 * d0Unscaled (b0 j) (out0 j)) =
        3 * w0 * (hammingDist c (fun k : Fin K0 => b0 ⟨k.val, lt_of_lt_of_le k.isLt hK0⟩) : ℝ) +
          w0 * ((N0 s - K0 : ℕ) : ℝ) := by
      intro K0 hK0 c b0 out0
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin (N0 s) => j.val < K0))
          (Finset.univ.filter (fun j : Fin (N0 s) => ¬ j.val < K0)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : Finset.univ.filter (fun j : Fin (N0 s) => j.val < K0) ∪
          Finset.univ.filter (fun j : Fin (N0 s) => ¬ j.val < K0) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (N0 s) => j.val < K0),
            w0 * d0Unscaled (b0 j) (out0 j) =
            ∑ k : Fin K0, w0 * d0Unscaled (b0 ⟨k.val, lt_of_lt_of_le k.isLt hK0⟩)
              (if c k then 1 else 0) := by
          symm
          refine Finset.sum_bij (fun (k : Fin K0) _ => (⟨k.val, lt_of_lt_of_le k.isLt hK0⟩ : Fin (N0 s)))
            ?_ ?_ ?_ ?_
          · intro k _; simp [k.isLt]
          · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro j hj
            have hlt : j.val < K0 := (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro k _; dsimp [out0]; rw [dif_pos k.isLt]
        rw [hbij]
        have hterm : ∀ k : Fin K0,
            w0 * d0Unscaled (b0 ⟨k.val, lt_of_lt_of_le k.isLt hK0⟩) (if c k then 1 else 0) =
            if c k ≠ b0 ⟨k.val, lt_of_lt_of_le k.isLt hK0⟩ then 3 * w0 else 0 := fun k => by
          cases c k <;> cases b0 ⟨k.val, lt_of_lt_of_le k.isLt hK0⟩ <;> simp [d0Unscaled] <;> ring
        simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        change (hammingDist c (fun k : Fin K0 => b0 ⟨k.val, lt_of_lt_of_le k.isLt hK0⟩) : ℝ) * (3 * w0) = _
        ring
      · have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin (N0 s) => ¬ j.val < K0),
            w0 * d0Unscaled (b0 j) (out0 j) = w0 := fun j hj => by
          dsimp [out0]; rw [dif_neg (Finset.mem_filter.mp hj).2]
          cases b0 j <;> simp [d0Unscaled]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have hcard_ge : (Finset.univ.filter (fun j : Fin (N0 s) => ¬ j.val < K0)).card = N0 s - K0 := by
          have hcard_lt : (Finset.univ.filter (fun j : Fin (N0 s) => j.val < K0)).card = K0 := by
            trans (Finset.univ : Finset (Fin K0)).card
            · symm
              refine Finset.card_bij (fun (k : Fin K0) _ => (⟨k.val, lt_of_lt_of_le k.isLt hK0⟩ : Fin (N0 s)))
                (fun k _ => by simp [k.isLt])
                (fun k₁ _ k₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
                (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            · simp
          have hsum := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_lt] at hsum
          omega
        rw [hcard_ge]; ring
    -- Now split into the 3 cases for `G s`!
    by_cases hB : -20 ≤ G s ∧ G s ≤ -(1 / 100 : ℝ)
    · -- ==================== MODE B (`-20 ≤ G s ≤ -1/100`) ====================
      rw [ite_eq_left hB]
      have hN0_ge : (n : ℝ) / 3 ≤ (N0 s : ℝ) := by
        rw [hN0_eq s]
        have h1 : -(20 * Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) * G s := by
          have := mul_le_mul_of_nonneg_left hB.1 hsqrt_pos.le; linarith
        have h2 : 1000 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right hsqrt_gt_1000.le hsqrt_pos.le
          rwa [Real.mul_self_sqrt hn_pos.le] at this
        linarith
      have hN0_le : (N0 s : ℝ) ≤ (n : ℝ) / 2 := by
        rw [hN0_eq s]
        have := mul_le_mul_of_nonneg_left hB.2 hsqrt_pos.le
        linarith
      have hN1_ge : (n : ℝ) / 2 ≤ (N1 s : ℝ) := by
        rw [hN1_eq s]
        have := mul_le_mul_of_nonneg_left hB.2 hsqrt_pos.le
        linarith
      have hN1_le : (N1 s : ℝ) ≤ (n : ℝ) / 2 + 10 * Real.sqrt (n : ℝ) := by
        rw [hN1_eq s]
        have := mul_le_mul_of_nonneg_left hB.1 hsqrt_pos.le
        linarith
      have hN1_pos : 1 ≤ N1 s := by
        have : (1 : ℝ) ≤ (N1 s : ℝ) := by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 2 ≤ n)]
        exact_mod_cast this
      -- Step B1: Exact-radius sphere covering on `I1` of radius `r1 = ⌊N1 * dc⌋`.
      have hN1_dc : 2 ≤ (N1 s : ℝ) * dc := by
        have h1 : 200 / dc < Real.sqrt (n : ℝ) :=
          lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hsqrt_gt_Rbig
        have h2 : 200 < Real.sqrt (n : ℝ) * dc := (div_lt_iff₀ dc_pos).mp h1
        have h3 : (n : ℝ) * dc > 200 * Real.sqrt (n : ℝ) := by
          have hmul := mul_lt_mul_of_pos_right h2 hsqrt_pos
          have hsq : Real.sqrt (n : ℝ) * dc * Real.sqrt (n : ℝ) = (n : ℝ) * dc := by
            rw [mul_right_comm, Real.mul_self_sqrt hn_pos.le]
          linarith only [hmul, hsq]
        have h4 := mul_le_mul_of_nonneg_right hN1_ge dc_pos.le
        linarith only [h3, h4, hsqrt_gt_1000]
      set r1 : ℕ := Nat.floor ((N1 s : ℝ) * dc)
      obtain ⟨hr1_le, hgap1⟩ := binaryEntropy_floor_gap dc_pos dc_lt_half.le hN1_dc
      obtain ⟨L1, C1, φ1, hL1_pos, hL1_log, hφ1⟩ := sphere_covering_with_log_bound hN1_pos hr1_le
      have hL1_log' : log2 (L1 : ℝ) ≤ (N1 s : ℝ) * (1 - binaryEntropy dc) +
          h2Deriv (dc / 2) + 2 * log2 ((n : ℝ) + 2) := by
        have hN1_le_n : (N1 s : ℝ) ≤ (n : ℝ) := by
          have : N1 s ≤ n := by have := hN0_add_N1 s; omega
          exact_mod_cast this
        have hlog_le : log2 ((N1 s : ℝ) + 2) ≤ log2 ((n : ℝ) + 2) :=
          log2_le_log2 (by linarith only [Nat.cast_nonneg (α := ℝ) (N1 s)]) (by linarith only [hN1_le_n])
        linarith only [hL1_log, hgap1, hlog_le]
      -- Step B2: Choose `K0` on `I0` so deterministic distortion `≤ n * D0` whenever `C1` decodes.
      let K0_real : ℝ := (w0 * (N0 s : ℝ) + C0 * (N1 s : ℝ) + (r1 : ℝ) - (n : ℝ) * D0) / (w0 * (1 - d0Minus))
      set K0 : ℕ := Nat.ceil K0_real
      have hK0_real_bounds : (n : ℝ) / 10 ≤ K0_real ∧ K0_real ≤ (n : ℝ) * (32 / 100) := by
        have hnum_eq : w0 * (N0 s : ℝ) + C0 * (N1 s : ℝ) + (N1 s : ℝ) * dc - (n : ℝ) * D0 =
            (n : ℝ) * (w0 / 8 - (p0 - dc) / 2) +
            Real.sqrt (n : ℝ) * G s / 2 * (w0 - C0 - dc) := by
          rw [hN0_eq s, hN1_eq s]; unfold D0; ring
        have hr1_le_Ndc : (r1 : ℝ) ≤ (N1 s : ℝ) * dc := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) dc_pos.le)
        have hr1_gt_Ndc : (N1 s : ℝ) * dc - 1 < (r1 : ℝ) := Nat.sub_one_lt_floor _
        have hw0_m_C0 : |w0 - C0 - dc| ≤ 2 := by
          have h1 : w0 - C0 = p0 + 2 * tau / lam1 := by unfold C0; ring
          rw [h1, abs_le]
          constructor <;> linarith only [p0_pos, p0_lt_half, dc_pos, dc_lt_p0, tau_pos, lam1_pos,
            two_tau_div_lam1_lt_one, div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) tau_pos) lam1_pos]
        have hfluct : |Real.sqrt (n : ℝ) * G s / 2 * (w0 - C0 - dc)| ≤ 20 * Real.sqrt (n : ℝ) := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos hsqrt_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hGabs : |G s| ≤ 20 := abs_le.mpr ⟨hB.1, by linarith only [hB.2]⟩
          have hprod : |G s| * |w0 - C0 - dc| ≤ 40 := by
            nlinarith only [hGabs, hw0_m_C0, abs_nonneg (G s), abs_nonneg (w0 - C0 - dc)]
          have hmul := mul_le_mul_of_nonneg_left hprod hsqrt_pos.le
          linarith only [hmul]
        have hfluct_lo : -(20 * Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) * G s / 2 * (w0 - C0 - dc) :=
          (abs_le.mp hfluct).1
        have hfluct_hi : Real.sqrt (n : ℝ) * G s / 2 * (w0 - C0 - dc) ≤ 20 * Real.sqrt (n : ℝ) :=
          (abs_le.mp hfluct).2
        have hden_pos : 0 < w0 * (1 - d0Minus) := mul_pos w0_pos h1md_pos
        have h1md_gt : (2 / 5 : ℝ) < 1 - d0Minus := by linarith only [d0Minus_lt_three_fifths]
        have h1md_lt1 : 1 - d0Minus < 1 := by linarith only [p0Minus_pos, show d0Minus = 3 * p0Minus from rfl]
        have hpmdc : p0 - dc < 1 := by linarith only [p0_lt_half, dc_pos]
        have hw0_big := w0_gt_3500
        have hn_big : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_mil
        have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 1000 := by
          nlinarith only [hsqrt_gt_1000, hsqrt_pos, Real.mul_self_sqrt hn_pos.le]
        constructor
        · dsimp [K0_real]; rw [le_div_iff₀ hden_pos]
          have hden_le : w0 * (1 - d0Minus) ≤ w0 := by nlinarith only [h1md_lt1, hw0_big]
          have hnum_ge : (n : ℝ) * (w0 / 8 - 1 / 2) - 20 * ((n : ℝ) / 1000) - 1 ≤
              w0 * (N0 s : ℝ) + C0 * (N1 s : ℝ) + (r1 : ℝ) - (n : ℝ) * D0 := by
            nlinarith only [hnum_eq, hr1_gt_Ndc, hfluct_lo, hpmdc, hn_big, hsqrt_le_n]
          nlinarith only [hden_le, hnum_ge, hw0_big, hn_big]
        · dsimp [K0_real]; rw [div_le_iff₀ hden_pos]
          have hden_ge : w0 * (2 / 5) ≤ w0 * (1 - d0Minus) := by nlinarith only [h1md_gt, hw0_big]
          have hnum_le : w0 * (N0 s : ℝ) + C0 * (N1 s : ℝ) + (r1 : ℝ) - (n : ℝ) * D0 ≤
              (n : ℝ) * (w0 / 8) + 20 * ((n : ℝ) / 1000) := by
            nlinarith only [hnum_eq, hr1_le_Ndc, hfluct_hi, dc_lt_p0, hn_big, hsqrt_le_n]
          nlinarith only [hden_ge, hnum_le, hw0_big, hn_big]
      have hK0_pos : 1 ≤ K0 := by
        have : (1 : ℝ) ≤ (K0 : ℝ) := by
          have : (n : ℝ) / 10 ≤ (K0 : ℝ) := le_trans hK0_real_bounds.1 (Nat.le_ceil _)
          have hn' : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_mil
          linarith only [this, hn']
        exact_mod_cast this
      have hK0_le_N0 : K0 ≤ N0 s := by
        have h1 : (K0 : ℝ) < K0_real + 1 := Nat.ceil_lt_add_one (by linarith only [hK0_real_bounds.1, hn_pos])
        have hn' : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_mil
        have h2 : (K0 : ℝ) ≤ (N0 s : ℝ) := by linarith only [h1, hn', hK0_real_bounds.2, hN0_ge]
        exact_mod_cast h2
      have hK0_p0m : 2 ≤ (K0 : ℝ) * p0Minus := by
        have h1 : 200 / p0Minus < Real.sqrt (n : ℝ) :=
          lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hsqrt_gt_Rbig
        have h2 : 200 < Real.sqrt (n : ℝ) * p0Minus := (div_lt_iff₀ p0Minus_pos).mp h1
        have h3 : (n : ℝ) * p0Minus > 200 * Real.sqrt (n : ℝ) := by
          have hmul := mul_lt_mul_of_pos_right h2 hsqrt_pos
          have hsq : Real.sqrt (n : ℝ) * p0Minus * Real.sqrt (n : ℝ) = (n : ℝ) * p0Minus := by
            rw [mul_right_comm, Real.mul_self_sqrt hn_pos.le]
          linarith only [hmul, hsq]
        have h4 : (n : ℝ) / 10 ≤ (K0 : ℝ) := le_trans hK0_real_bounds.1 (Nat.le_ceil _)
        nlinarith only [h3, h4, hsqrt_gt_1000, p0Minus_pos]
      set r0 : ℕ := Nat.floor ((K0 : ℝ) * p0Minus)
      obtain ⟨hr0_le, hgap0⟩ := binaryEntropy_floor_gap p0Minus_pos p0Minus_lt_half.le hK0_p0m
      obtain ⟨L0, C0cov, φ0, hL0_pos, hL0_log, hφ0⟩ := sphere_covering_with_log_bound hK0_pos hr0_le
      have hL0_log' : log2 (L0 : ℝ) ≤
          lam1 * (w0 * (N0 s : ℝ) + C0 * (N1 s : ℝ) + (N1 s : ℝ) * dc - (n : ℝ) * D0) +
          r0Minus + h2Deriv (p0Minus / 2) + 2 * log2 ((n : ℝ) + 2) := by
        have hK0_le_n : (K0 : ℝ) ≤ (n : ℝ) := by
          have : K0 ≤ n := by have := hN0_add_N1 s; omega
          exact_mod_cast this
        have hlog_le : log2 ((K0 : ℝ) + 2) ≤ log2 ((n : ℝ) + 2) :=
          log2_le_log2 (by linarith only [Nat.cast_nonneg (α := ℝ) K0]) (by linarith only [hK0_le_n])
        have hK0_lt : (K0 : ℝ) < K0_real + 1 := Nat.ceil_lt_add_one (by linarith only [hK0_real_bounds.1, hn_pos])
        have hr1_le_Ndc : (r1 : ℝ) ≤ (N1 s : ℝ) * dc := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) dc_pos.le)
        have hmul_K0 : (K0 : ℝ) * r0Minus ≤
            lam1 * (w0 * (N0 s : ℝ) + C0 * (N1 s : ℝ) + (N1 s : ℝ) * dc - (n : ℝ) * D0) + r0Minus := by
          have h1 : K0_real * r0Minus =
              lam1 * (w0 * (N0 s : ℝ) + C0 * (N1 s : ℝ) + (r1 : ℝ) - (n : ℝ) * D0) := by
            dsimp [K0_real]
            rw [← hlam_w0_1md, mul_comm lam1, ← mul_assoc, div_mul_cancel₀ _ (mul_pos w0_pos h1md_pos).ne', mul_comm]
          nlinarith only [h1, hK0_lt, hr1_le_Ndc, hr0_pos, lam1_pos]
        have hdef : 1 - binaryEntropy p0Minus = r0Minus := rfl
        rw [hdef] at hgap0
        linarith only [hL0_log, hgap0, hlog_le, hmul_K0]
      -- Step B3: Number of bins `M1 = Mn / L0`, prove `M1 ≥ 1` and lower bound `log2 M1`.
      set M1 : ℕ := Mn / L0
      have hlog_diff : (N1 s : ℝ) * gFun dc - Real.sqrt (n : ℝ) * (tau * G s + cRate) -
          (r0Minus + h2Deriv (p0Minus / 2) + 2 * log2 ((n : ℝ) + 2) + 2) ≤
          log2 (Mn : ℝ) - log2 (L0 : ℝ) - 1 := by
        have hg_eq : lam1 * (p0 - dc) = gFun dc := gFun_dc_eq.symm
        have hcomb : expM - lam1 * (w0 * (N0 s : ℝ) + C0 * (N1 s : ℝ) + (N1 s : ℝ) * dc - (n : ℝ) * D0) =
            (N1 s : ℝ) * gFun dc - Real.sqrt (n : ℝ) * (tau * G s + cRate) := by
          have hrew : expM - lam1 * (w0 * (N0 s : ℝ) + C0 * (N1 s : ℝ) + (N1 s : ℝ) * dc - (n : ℝ) * D0) =
              (N1 s : ℝ) * (lam1 * (p0 - dc)) -
              (lam1 * w0 * (N0 s : ℝ) + lam1 * (p0 + C0) * (N1 s : ℝ) - ((n : ℝ) * (lamStar / 8) + lam1 * (n : ℝ) * D0)) -
              cRate * Real.sqrt (n : ℝ) := by dsimp [expM]; ring
          rw [hrew, hlam_w0, hg_eq, hlin_ident s]; ring
        linarith only [hcomb, hlog2_Mn_ge, hL0_log']
      have hM1_pos : 0 < M1 := by
        have hg_pos : 0 < gFun dc := gFun_pos dc_pos.le dc_lt_half
        have hrem_small : r0Minus + h2Deriv (p0Minus / 2) + 2 * log2 ((n : ℝ) + 2) + 2 ≤
            Real.sqrt (n : ℝ) * (-(tau * G s + cRate)) := by
          have h1 : r0Minus + h2Deriv (p0Minus / 2) + 2 * log2 ((n : ℝ) + 2) + 2 ≤
              Clog * log2 ((n : ℝ) + 2) := by
            dsimp [Clog]; nlinarith only [hlog2_n2_ge1, hB0_pos, hB1_pos, hr0_pos, h2Deriv_conv_dc_pos]
          have h2 : ε_slack ≤ tau / 1000 := min_le_left _ _
          have h3 : (tau / 1000) ≤ -(tau * G s + cRate) := by dsimp [cRate]; nlinarith only [hB.2, tau_pos]
          nlinarith only [h1, h2, h3, hlog_n, hsqrt_pos]
        have hdiff_ge0 : (0 : ℝ) ≤ log2 (Mn : ℝ) - log2 (L0 : ℝ) := by
          have hN1g_nn : 0 ≤ (N1 s : ℝ) * gFun dc := mul_nonneg (Nat.cast_nonneg _) hg_pos.le
          linarith only [hlog_diff, hrem_small, hN1g_nn]
        have hle : (L0 : ℝ) ≤ (Mn : ℝ) := by
          by_contra hlt; push Not at hlt
          have := log2_lt_log2 (Nat.cast_pos.mpr hMn_pos) hlt
          linarith
        exact Nat.div_pos (by exact_mod_cast hle) hL0_pos
      have hlog2_M1_ge : log2 (Mn : ℝ) - log2 (L0 : ℝ) - 1 ≤ log2 (M1 : ℝ) := by
        have hMn_div : (Mn : ℝ) / (L0 : ℝ) < (M1 : ℝ) + 1 := by
          have hnat : Mn < (M1 + 1) * L0 := by
            rw [Nat.add_mul, one_mul]
            exact Nat.lt_div_mul_add hL0_pos
          have hcast : (Mn : ℝ) < ((M1 : ℝ) + 1) * (L0 : ℝ) := by exact_mod_cast hnat
          exact (div_lt_iff₀ (Nat.cast_pos.mpr hL0_pos)).mpr hcast
        have hM1_ge_half : (Mn : ℝ) / (2 * (L0 : ℝ)) ≤ (M1 : ℝ) := by
          have hM1_1 : (1 : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hM1_pos
          have : (Mn : ℝ) / (L0 : ℝ) ≤ 2 * (M1 : ℝ) := by linarith
          rw [div_le_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr hL0_pos))]
          have h2 := (div_le_iff₀ (Nat.cast_pos.mpr hL0_pos)).mp this
          linarith
        have h := log2_le_log2 (div_pos (Nat.cast_pos.mpr hMn_pos) (mul_pos (by norm_num) (Nat.cast_pos.mpr hL0_pos))) hM1_ge_half
        rw [log2_div_pos (Nat.cast_pos.mpr hMn_pos) (mul_pos (by norm_num) (Nat.cast_pos.mpr hL0_pos)),
          log2_mul_pos (by norm_num) (Nat.cast_pos.mpr hL0_pos), log2_two] at h
        linarith
      -- Step B4: Decoding radius `t_n` and random binning collision bound `≤ 1 / 1024`.
      let overhead : ℝ := r0Minus + h2Deriv (p0Minus / 2) + h2Deriv (dc / 2) + 4 * log2 ((n : ℝ) + 2) + 13
      set tn_real : ℝ := (N1 s : ℝ) * binaryConv p0 dc +
        (-Real.sqrt (n : ℝ) * (tau * G s + cRate) - overhead) / h2Deriv (binaryConv p0 dc)
      set tn : ℕ := Nat.floor tn_real
      have hover_le : overhead ≤ ε_slack * Real.sqrt (n : ℝ) := by
        have h1 : overhead ≤ Clog * log2 ((n : ℝ) + 2) := by
          dsimp [overhead, Clog]; nlinarith only [hlog2_n2_ge1, hB0_pos, hB1_pos, hr0_pos, h2Deriv_conv_dc_pos]
        exact le_trans h1 hlog_n
      have htn_real_ge : (N1 s : ℝ) * binaryConv p0 dc +
          10.2 * Real.sqrt ((n : ℝ) * p0 * (1 - p0) / 2) ≤ tn_real := by
        have hslack : (10.5 : ℝ) * sigB ≤ -(tau * G s + cRate) := by
          have htau : tau = 1400 * sigB := rfl
          dsimp [cRate]; nlinarith only [htau, hB.2, sigB_pos]
        have hover_sig : overhead ≤ (0.1 : ℝ) * sigB * Real.sqrt (n : ℝ) := by
          have hεs : ε_slack ≤ sigB / 10 := min_le_right _ _
          nlinarith only [hεs, hover_le, hsqrt_pos]
        have hnum : (10.2 : ℝ) * sigB * Real.sqrt (n : ℝ) ≤
            -Real.sqrt (n : ℝ) * (tau * G s + cRate) - overhead := by
          nlinarith only [hslack, hover_sig, hsqrt_pos, sigB_pos]
        have hdiv : (10.2 : ℝ) * (sigB / h2Deriv (binaryConv p0 dc)) * Real.sqrt (n : ℝ) ≤
            (-Real.sqrt (n : ℝ) * (tau * G s + cRate) - overhead) / h2Deriv (binaryConv p0 dc) := by
          rw [le_div_iff₀ h2Deriv_conv_dc_pos]
          have hrew : (10.2 : ℝ) * (sigB / h2Deriv (binaryConv p0 dc)) * Real.sqrt (n : ℝ) * h2Deriv (binaryConv p0 dc) =
              (10.2 : ℝ) * sigB * Real.sqrt (n : ℝ) := by
            field_simp [h2Deriv_conv_dc_pos.ne']
          linarith only [hnum, hrew]
        have hratio : sigB / h2Deriv (binaryConv p0 dc) * Real.sqrt (n : ℝ) =
            Real.sqrt ((n : ℝ) * p0 * (1 - p0) / 2) := by
          unfold sigB
          rw [mul_div_cancel_left₀ _ h2Deriv_conv_dc_pos.ne', ← Real.sqrt_mul (by nlinarith only [p0_pos, p0_lt_half])]
          congr 1; ring
        dsimp [tn_real]
        nlinarith only [hdiv, hratio]
      have htn_real_nonneg : 0 ≤ tn_real := by
        have h1 : 0 ≤ (N1 s : ℝ) * binaryConv p0 dc := mul_nonneg (Nat.cast_nonneg _) hconv_pos.le
        have h2 : 0 ≤ 10.2 * Real.sqrt ((n : ℝ) * p0 * (1 - p0) / 2) := by positivity
        linarith only [htn_real_ge, h1, h2]
      have h2tn_le_N1 : 2 * tn ≤ N1 s := by
        have htn_le : (tn : ℝ) ≤ tn_real := Nat.floor_le htn_real_nonneg
        have hup : -Real.sqrt (n : ℝ) * (tau * G s + cRate) - overhead ≤ 20 * tau * Real.sqrt (n : ℝ) := by
          have hover_nn : 0 ≤ overhead := by dsimp [overhead]; linarith only [hr0_pos, hB0_pos, hB1_pos, hlog2_n2_ge1]
          have h1 : -(tau * G s + cRate) ≤ 20 * tau := by nlinarith only [hB.1, hcRate_pos, tau_pos]
          have h2 := mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
          linarith only [h2, hover_nn]
        have hgap_half : 20 * tau * Real.sqrt (n : ℝ) / h2Deriv (binaryConv p0 dc) ≤
            (N1 s : ℝ) * (1 / 2 - binaryConv p0 dc) := by
          have h1 : 40 * tau / (h2Deriv (binaryConv p0 dc) * (1 / 2 - binaryConv p0 dc)) < Real.sqrt (n : ℝ) :=
            lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hsqrt_gt_Rbig
          have hden : 0 < h2Deriv (binaryConv p0 dc) * (1 / 2 - binaryConv p0 dc) :=
            mul_pos h2Deriv_conv_dc_pos (by linarith only [hconv_lt_half])
          have h2 : 40 * tau < Real.sqrt (n : ℝ) * (h2Deriv (binaryConv p0 dc) * (1 / 2 - binaryConv p0 dc)) :=
            (div_lt_iff₀ hden).mp h1
          have h3 := mul_lt_mul_of_pos_left h2 hsqrt_pos
          have h4 : 40 * tau * Real.sqrt (n : ℝ) < (n : ℝ) * (h2Deriv (binaryConv p0 dc) * (1 / 2 - binaryConv p0 dc)) := by
            have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            have h3' : 40 * tau * Real.sqrt (n : ℝ) <
                (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (h2Deriv (binaryConv p0 dc) * (1 / 2 - binaryConv p0 dc)) := by
              have hl : Real.sqrt (n : ℝ) * (40 * tau) = 40 * tau * Real.sqrt (n : ℝ) := by ring
              have hr : Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * (h2Deriv (binaryConv p0 dc) * (1 / 2 - binaryConv p0 dc))) =
                  (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (h2Deriv (binaryConv p0 dc) * (1 / 2 - binaryConv p0 dc)) := by ring
              linarith only [h3, hl, hr]
            rwa [hsq] at h3'
          rw [div_le_iff₀ h2Deriv_conv_dc_pos]
          have hmul := mul_le_mul_of_nonneg_right hN1_ge hden.le
          have hrew : (N1 s : ℝ) * (h2Deriv (binaryConv p0 dc) * (1 / 2 - binaryConv p0 dc)) =
              (N1 s : ℝ) * (1 / 2 - binaryConv p0 dc) * h2Deriv (binaryConv p0 dc) := by ring
          have hrew2 : (n : ℝ) / 2 * (h2Deriv (binaryConv p0 dc) * (1 / 2 - binaryConv p0 dc)) =
              (n : ℝ) * (h2Deriv (binaryConv p0 dc) * (1 / 2 - binaryConv p0 dc)) / 2 := by ring
          linarith only [h4, hmul, hrew, hrew2]
        have htn_half : (tn : ℝ) ≤ (N1 s : ℝ) / 2 := by
          dsimp [tn_real] at htn_le
          have hdiv : (-Real.sqrt (n : ℝ) * (tau * G s + cRate) - overhead) / h2Deriv (binaryConv p0 dc) ≤
              20 * tau * Real.sqrt (n : ℝ) / h2Deriv (binaryConv p0 dc) :=
            div_le_div_of_nonneg_right hup h2Deriv_conv_dc_pos.le
          linarith only [htn_le, hdiv, hgap_half]
        have : (2 * tn : ℝ) ≤ (N1 s : ℝ) := by linarith only [htn_half]
        exact_mod_cast this
      -- Random binning hash `h : Fin L1 → Fin M1` with collision prob `≤ 1 / 1024`.
      obtain ⟨hBin, hhBin⟩ := random_binning_exists hM1_pos tn φ1 C1 p0_pos.le (by linarith only [p0_lt_half])
      have hcoll_le : (L1 : ℝ) / (M1 : ℝ) *
          ((∑ j ∈ Finset.range (tn + 1), (Nat.choose (N1 s) j : ℝ)) / (2 : ℝ) ^ (N1 s)) ≤ 1 / 1024 := by
        have hball := hamming_ball_le_h2 hN1_pos h2tn_le_N1
        have hN1pos' : (0 : ℝ) < N1 s := Nat.cast_pos.mpr hN1_pos
        have htn_div_mem : 0 ≤ (tn : ℝ) / (N1 s : ℝ) ∧ (tn : ℝ) / (N1 s : ℝ) ≤ 1 :=
          ⟨div_nonneg (Nat.cast_nonneg _) hN1pos'.le,
           (div_le_one hN1pos').mpr (by exact_mod_cast (by omega : tn ≤ N1 s))⟩
        have htan := binaryEntropy_le_tangent hconv_pos (by linarith only [hconv_lt_half]) htn_div_mem.1 htn_div_mem.2
        have hN1_h2 : (N1 s : ℝ) * binaryEntropy ((tn : ℝ) / (N1 s : ℝ)) ≤
            (N1 s : ℝ) * binaryEntropy (binaryConv p0 dc) +
              h2Deriv (binaryConv p0 dc) * ((tn : ℝ) - (N1 s : ℝ) * binaryConv p0 dc) := by
          have h1 := mul_le_mul_of_nonneg_left htan hN1pos'.le
          have h2 : (N1 s : ℝ) * ((tn : ℝ) / (N1 s : ℝ) - binaryConv p0 dc) =
              (tn : ℝ) - (N1 s : ℝ) * binaryConv p0 dc := by
            field_simp [hN1pos'.ne']
          have hrew : (N1 s : ℝ) * (binaryEntropy (binaryConv p0 dc) +
              h2Deriv (binaryConv p0 dc) * ((tn : ℝ) / (N1 s : ℝ) - binaryConv p0 dc)) =
              (N1 s : ℝ) * binaryEntropy (binaryConv p0 dc) +
              h2Deriv (binaryConv p0 dc) * ((N1 s : ℝ) * ((tn : ℝ) / (N1 s : ℝ) - binaryConv p0 dc)) := by ring
          rw [hrew, h2] at h1
          exact h1
        have htn_le_real : (tn : ℝ) ≤ tn_real := Nat.floor_le htn_real_nonneg
        have hexp_sum : log2 (L1 : ℝ) - log2 (M1 : ℝ) +
            (N1 s : ℝ) * (binaryEntropy ((tn : ℝ) / (N1 s : ℝ)) - 1) ≤ -10 := by
          have h1 : h2Deriv (binaryConv p0 dc) * ((tn : ℝ) - (N1 s : ℝ) * binaryConv p0 dc) ≤
              -Real.sqrt (n : ℝ) * (tau * G s + cRate) - overhead := by
            have hle' : (tn : ℝ) - (N1 s : ℝ) * binaryConv p0 dc ≤
                (-Real.sqrt (n : ℝ) * (tau * G s + cRate) - overhead) / h2Deriv (binaryConv p0 dc) := by
              dsimp [tn_real] at htn_le_real; linarith
            have := mul_le_mul_of_nonneg_left hle' h2Deriv_conv_dc_pos.le
            rwa [mul_div_cancel₀ _ h2Deriv_conv_dc_pos.ne'] at this
          have hg_def : gFun dc = binaryEntropy (binaryConv p0 dc) - binaryEntropy dc := rfl
          dsimp [overhead] at h1
          rw [hg_def] at hlog_diff
          linarith only [hL1_log', hlog2_M1_ge, hlog_diff, hN1_h2, h1]
        have hpow_le : (2 : ℝ) ^ (log2 (L1 : ℝ) - log2 (M1 : ℝ) +
            (N1 s : ℝ) * (binaryEntropy ((tn : ℝ) / (N1 s : ℝ)) - 1)) ≤ 1 / 1024 := by
          calc _ ≤ (2 : ℝ) ^ (-10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_sum
            _ = 1 / 1024 := by norm_num
        have hpow_eq : (2 : ℝ) ^ (log2 (L1 : ℝ) - log2 (M1 : ℝ) +
            (N1 s : ℝ) * (binaryEntropy ((tn : ℝ) / (N1 s : ℝ)) - 1)) =
            (L1 : ℝ) / (M1 : ℝ) * ((2 : ℝ) ^ ((N1 s : ℝ) * binaryEntropy ((tn : ℝ) / (N1 s : ℝ))) / (2 : ℝ) ^ (N1 s)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
            two_rpow_log2 (Nat.cast_pos.mpr hL1_pos), two_rpow_log2 (Nat.cast_pos.mpr hM1_pos),
            mul_sub, mul_one, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        calc (L1 : ℝ) / (M1 : ℝ) * ((∑ j ∈ Finset.range (tn + 1), (Nat.choose (N1 s) j : ℝ)) / (2 : ℝ) ^ (N1 s))
            ≤ (L1 : ℝ) / (M1 : ℝ) * ((2 : ℝ) ^ ((N1 s : ℝ) * binaryEntropy ((tn : ℝ) / (N1 s : ℝ))) / (2 : ℝ) ^ (N1 s)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hball (by positivity)) (by positivity)
          _ = (2 : ℝ) ^ (log2 (L1 : ℝ) - log2 (M1 : ℝ) + (N1 s : ℝ) * (binaryEntropy ((tn : ℝ) / (N1 s : ℝ)) - 1)) := hpow_eq.symm
          _ ≤ 1 / 1024 := hpow_le
      -- Step B5: Define the deterministic Mode B encoder & decoder!
      have hprod_le : L0 * M1 ≤ Mn := by
        dsimp [M1]; rw [mul_comm]; exact Nat.div_mul_le_self Mn L0
      let enc_s : (Fin n → Fin 4) → Fin Mn := fun x =>
        let b0 := getB0 x
        let b1 := getB1 x
        let m0 := φ0 (fun k : Fin K0 => b0 ⟨k.val, lt_of_lt_of_le k.isLt hK0_le_N0⟩)
        let m1 := hBin (φ1 b1)
        ⟨m0.val * M1 + m1.val, lt_of_lt_of_le (by
          have h1 : m0.val * M1 + m1.val < m0.val * M1 + M1 := Nat.add_lt_add_left m1.isLt _
          have h2 : (m0.val + 1) * M1 ≤ L0 * M1 := Nat.mul_le_mul_right M1 m0.isLt
          linarith) hprod_le⟩
      let dec_s : Fin Mn → (Fin n → Fin 3) → (Fin n → Fin 3) := fun m y =>
        let m0_val := m.val / M1
        let m1_val := m.val % M1
        let y1 := getY1 y
        -- Find a `u1 : Fin L1` with `hBin u1 = m1_val` and `hammingDist (C1 u1) y1 ≤ tn`.
        let cand : Finset (Fin L1) :=
          Finset.univ.filter (fun u => (hBin u).val = m1_val ∧ hammingDist (C1 u) y1 ≤ tn)
        let u1_hat : Fin L1 := if hc : cand.Nonempty then hc.choose else ⟨0, hL1_pos⟩
        fun i =>
          if hs : s i = false then
            let j := (e0 s).symm ⟨i, hs⟩
            if hj : j.val < K0 then
              if hm0 : m0_val < L0 then
                if C0cov ⟨m0_val, hm0⟩ ⟨j.val, hj⟩ then 1 else 0
              else 2
            else 2
          else
            have hs1 : s i = true := by cases h : s i <;> simp_all
            let j := (e1 s).symm ⟨i, hs1⟩
            if C1 u1_hat j then 1 else 0
      refine ⟨enc_s, dec_s, ?_⟩
      dsimp only
      -- Whenever `hammingDist (C1 (φ1 b1)) y1 ≤ tn` AND there is no collision, `u1_hat = φ1 b1`
      -- and the realized distortion is deterministically `≤ n * D0`!
      have hgood_ok : ∀ (b0 : Fin (N0 s) → Bool) (bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool)),
          let y1 : Fin (N1 s) → Bool := fun j => xor (bz1.1 j) (bz1.2 j)
          hammingDist (C1 (φ1 bz1.1)) y1 ≤ tn →
          (¬ ∃ u' : Fin L1, u' ≠ φ1 bz1.1 ∧ hBin u' = hBin (φ1 bz1.1) ∧ hammingDist (C1 u') y1 ≤ tn) →
          ((1 / (n : ℝ)) * ∑ i : Fin n,
            srcD.dist (recon s b0 bz1 i).1
              (dec_s (enc_s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) i)) ≤ D0 := by
        intro b0 bz1 y1 hdist_y1 hnocoll
        set m0 := φ0 (fun k : Fin K0 => b0 ⟨k.val, lt_of_lt_of_le k.isLt hK0_le_N0⟩)
        set m1 := hBin (φ1 bz1.1)
        have hm_val : (enc_s (fun j => (recon s b0 bz1 j).1)).val = m0.val * M1 + m1.val := by
          dsimp [enc_s]; rw [hgetB0, hgetB1]
        have hm0_rec : (enc_s (fun j => (recon s b0 bz1 j).1)).val / M1 = m0.val := by
          rw [hm_val, mul_comm m0.val M1, Nat.mul_add_div hM1_pos, Nat.div_eq_of_lt m1.isLt, add_zero]
        have hm1_rec : (enc_s (fun j => (recon s b0 bz1 j).1)).val % M1 = m1.val := by
          rw [hm_val, mul_comm m0.val M1, Nat.mul_add_mod, Nat.mod_eq_of_lt m1.isLt]
        -- Show `cand = {φ1 bz1.1}`, hence `u1_hat = φ1 bz1.1`!
        have hu1_eq : (let cand := Finset.univ.filter (fun u : Fin L1 =>
            (hBin u).val = (enc_s (fun j => (recon s b0 bz1 j).1)).val % M1 ∧
            hammingDist (C1 u) (getY1 (fun j => (recon s b0 bz1 j).2)) ≤ tn)
            if hc : cand.Nonempty then hc.choose else ⟨0, hL1_pos⟩) = φ1 bz1.1 := by
          dsimp only
          set cand := Finset.univ.filter (fun u : Fin L1 =>
            (hBin u).val = (enc_s (fun j => (recon s b0 bz1 j).1)).val % M1 ∧
            hammingDist (C1 u) (getY1 (fun j => (recon s b0 bz1 j).2)) ≤ tn)
          have hmem : φ1 bz1.1 ∈ cand := by
            simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and, hm1_rec, hgetY1]
            exact ⟨rfl, hdist_y1⟩
          have hne : cand.Nonempty := ⟨φ1 bz1.1, hmem⟩
          rw [dite_eq_left hne]
          have hch : (hBin hne.choose).val = m1.val ∧ hammingDist (C1 hne.choose) y1 ≤ tn := by
            simpa only [cand, Finset.mem_filter, Finset.mem_univ, true_and, hm1_rec, hgetY1] using hne.choose_spec
          by_contra hneq
          exact hnocoll ⟨hne.choose, hneq, Fin.ext hch.1, hch.2⟩
        -- Compute total distortion `≤ n * D0`!
        rw [one_div, inv_mul_le_iff₀ hn_pos, hdist_split_block]
        have hI0_sum : (∑ j : Fin (N0 s), w0 * d0Unscaled (b0 j)
            (dec_s (enc_s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) (e0 s j).1)) =
            3 * w0 * (r0 : ℝ) + w0 * ((N0 s - K0 : ℕ) : ℝ) := by
          have hout : ∀ j : Fin (N0 s),
              dec_s (enc_s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) (e0 s j).1 =
              if hj : j.val < K0 then (if C0cov m0 ⟨j.val, hj⟩ then 1 else 0) else 2 := by
            intro j
            have hs : s (e0 s j).1 = false := (e0 s j).2
            dsimp only [dec_s]; rw [dite_eq_left hs]
            have hidx : (e0 s).symm ⟨(e0 s j).1, hs⟩ = j := by
              have : (⟨(e0 s j).1, hs⟩ : {k : Fin n // s k = false}) = e0 s j := Subtype.ext rfl
              rw [this, Equiv.symm_apply_apply]
            rw [hidx, hm0_rec]
            by_cases hj : j.val < K0
            · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left m0.isLt]
            · rw [dite_eq_right hj, dite_eq_right hj]
          simp_rw [hout]
          rw [hd0_code K0 hK0_le_N0 (C0cov m0) b0, hφ0]
        have hI1_sum : (∑ j : Fin (N1 s), (C0 + d1Unscaled (bz1.1 j)
            (dec_s (enc_s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) (e1 s j).1))) =
            C0 * (N1 s : ℝ) + (r1 : ℝ) := by
          have hout : ∀ j : Fin (N1 s),
              dec_s (enc_s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) (e1 s j).1 =
              if C1 (φ1 bz1.1) j then 1 else 0 := by
            intro j
            have hs1 : s (e1 s j).1 = true := (e1 s j).2
            have hs0 : ¬ (s (e1 s j).1 = false) := by rw [hs1]; decide
            dsimp only [dec_s]; rw [dif_neg hs0]
            have hidx : (e1 s).symm ⟨(e1 s j).1, hs1⟩ = j := by
              have : (⟨(e1 s j).1, hs1⟩ : {k : Fin n // s k = true}) = e1 s j := Subtype.ext rfl
              rw [this, Equiv.symm_apply_apply]
            rw [hidx, hu1_eq]
          simp_rw [hout, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have hd1_eq : ∀ j : Fin (N1 s), d1Unscaled (bz1.1 j) (if C1 (φ1 bz1.1) j then 1 else 0) =
              if C1 (φ1 bz1.1) j ≠ bz1.1 j then (1 : ℝ) else 0 := fun j => by
            cases C1 (φ1 bz1.1) j <;> cases bz1.1 j <;> simp [d1Unscaled]
          simp_rw [hd1_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hhd : (Finset.univ.filter (fun j : Fin (N1 s) => C1 (φ1 bz1.1) j ≠ bz1.1 j)).card = r1 :=
            hφ1 bz1.1
          rw [hhd]; ring
        rw [hI0_sum, hI1_sum]
        have hr0_le_K : (r0 : ℝ) ≤ (K0 : ℝ) * p0Minus := Nat.floor_le (by positivity)
        have hsub_cast : ((N0 s - K0 : ℕ) : ℝ) = (N0 s : ℝ) - (K0 : ℝ) := Nat.cast_sub hK0_le_N0
        have hK0_ge : K0_real ≤ (K0 : ℝ) := Nat.le_ceil _
        have hK0_ineq : w0 * (N0 s : ℝ) + C0 * (N1 s : ℝ) + (r1 : ℝ) - (n : ℝ) * D0 ≤
            (K0 : ℝ) * (w0 * (1 - d0Minus)) := by
          have := (div_le_iff₀ (mul_pos w0_pos h1md_pos)).mp hK0_ge
          linarith
        rw [hsub_cast]
        unfold d0Minus at hK0_ineq
        nlinarith only [hr0_le_K, hK0_ineq, w0_pos]
      -- Now bound the conditional excess probability by `P(d_H > tn) + P(collision) ≤ 11/1000 + 1/1024 ≤ 12/1000`!
      have hbad_le : ∀ (b0 : Fin (N0 s) → Bool),
          (∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool), (PBZ (N1 s)).pmf bz1 *
            if ((1 / (n : ℝ)) * ∑ i : Fin n,
              srcD.dist (recon s b0 bz1 i).1
                (dec_s (enc_s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) i)) > D0
            then (1 : ℝ) else 0) ≤
          (∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool),
            if hammingDist (C1 (φ1 bz1.1)) (fun j => xor (bz1.1 j) (bz1.2 j)) > tn
            then (PBZ (N1 s)).pmf bz1 else 0) +
          (∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool),
            if ∃ u' : Fin L1, u' ≠ φ1 bz1.1 ∧ hBin u' = hBin (φ1 bz1.1) ∧
              hammingDist (C1 u') (fun j => xor (bz1.1 j) (bz1.2 j)) ≤ tn
            then (PBZ (N1 s)).pmf bz1 else 0) := by
        intro b0
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun bz1 _ => ?_
        have hnn := (PBZ (N1 s)).nonneg bz1
        by_cases h1 : hammingDist (C1 (φ1 bz1.1)) (fun j => xor (bz1.1 j) (bz1.2 j)) > tn
        · rw [ite_eq_left h1]
          split_ifs <;> linarith
        · by_cases h2 : ∃ u' : Fin L1, u' ≠ φ1 bz1.1 ∧ hBin u' = hBin (φ1 bz1.1) ∧
              hammingDist (C1 u') (fun j => xor (bz1.1 j) (bz1.2 j)) ≤ tn
          · rw [ite_eq_right h1, ite_eq_left h2]
            split_ifs <;> linarith
          · have hok := hgood_ok b0 bz1 (not_lt.mp h1) h2
            rw [ite_eq_right (not_lt.mpr hok), ite_eq_right h1, ite_eq_right h2]
            simp
      -- Bound `P(hammingDist (C1 (φ1 b1)) (b1 ⊕ z1) > tn) ≤ 11 / 1000` by Chebyshev for EACH fixed `b1`!
      have hdist_tail :
          (∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool),
            if hammingDist (C1 (φ1 bz1.1)) (fun j => xor (bz1.1 j) (bz1.2 j)) > tn
            then (PBZ (N1 s)).pmf bz1 else 0) ≤ 11 / 1000 := by
        rw [Fintype.sum_prod_type]
        have heach_b1 : ∀ b1 : Fin (N1 s) → Bool,
            (∑ z1 : Fin (N1 s) → Bool,
              if hammingDist (C1 (φ1 b1)) (fun j => xor (b1 j) (z1 j)) > tn
              then (bernProdDist (fun _ : Fin (N1 s) => p0) (fun _ => p0_pos.le) (fun _ => by linarith [p0_lt_half])).pmf z1
              else 0) ≤ 11 / 1000 := by
          intro b1
          set u1 := C1 (φ1 b1)
          -- Flip coordinates where `u1 j ≠ b1 j` via involution `z ↦ (fun j => xor (u1 j != b1 j) (z j))`!
          let q : Fin (N1 s) → ℝ := fun j => if u1 j ≠ b1 j then 1 - p0 else p0
          have hq0 : ∀ j, 0 ≤ q j := fun j => by dsimp [q]; split_ifs <;> linarith [p0_pos, p0_lt_half]
          have hq1 : ∀ j, q j ≤ 1 := fun j => by dsimp [q]; split_ifs <;> linarith [p0_pos, p0_lt_half]
          let eflip : (Fin (N1 s) → Bool) ≃ (Fin (N1 s) → Bool) :=
            { toFun := fun z j => xor (decide (u1 j ≠ b1 j)) (z j)
              invFun := fun z j => xor (decide (u1 j ≠ b1 j)) (z j)
              left_inv := fun z => by funext j; simp [Bool.xor_assoc]
              right_inv := fun z => by funext j; simp [Bool.xor_assoc] }
          have hsum_eq : (∑ z1 : Fin (N1 s) → Bool,
              if hammingDist u1 (fun j => xor (b1 j) (z1 j)) > tn
              then (bernProdDist (fun _ : Fin (N1 s) => p0) (fun _ => p0_pos.le) (fun _ => by linarith [p0_lt_half])).pmf z1
              else 0) =
            ∑ w : Fin (N1 s) → Bool,
              if (∑ j : Fin (N1 s), (if w j then (1 : ℝ) else 0)) > (tn : ℝ)
              then (bernProdDist q hq0 hq1).pmf w else 0 := by
            rw [← Fintype.sum_equiv eflip.symm
              (fun w => if hammingDist u1 (fun j => xor (b1 j) (eflip.symm w j)) > tn
                then (bernProdDist (fun _ : Fin (N1 s) => p0) (fun _ => p0_pos.le) (fun _ => by linarith [p0_lt_half])).pmf (eflip.symm w)
                else 0)
              (fun z1 => if hammingDist u1 (fun j => xor (b1 j) (z1 j)) > tn
                then (bernProdDist (fun _ : Fin (N1 s) => p0) (fun _ => p0_pos.le) (fun _ => by linarith [p0_lt_half])).pmf z1
                else 0)
              (fun _ => rfl)]
            refine Finset.sum_congr rfl fun w _ => ?_
            have hpmf : (bernProdDist (fun _ : Fin (N1 s) => p0) (fun _ => p0_pos.le) (fun _ => by linarith [p0_lt_half])).pmf (eflip.symm w) =
                (bernProdDist q hq0 hq1).pmf w := by
              change ∏ j : Fin (N1 s), _ = ∏ j : Fin (N1 s), _
              refine Finset.prod_congr rfl fun j _ => ?_
              dsimp [eflip, q, ProbDist.bernoulli]
              cases hu : u1 j <;> cases hb : b1 j <;> cases hw : w j <;> simp
            have hhd : (hammingDist u1 (fun j => xor (b1 j) (eflip.symm w j)) : ℝ) =
                ∑ j : Fin (N1 s), (if w j then (1 : ℝ) else 0) := by
              have hset : Finset.univ.filter (fun j : Fin (N1 s) => u1 j ≠ xor (b1 j) (eflip.symm w j)) =
                  Finset.univ.filter (fun j : Fin (N1 s) => w j = true) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, eflip]
                cases hu : u1 j <;> cases hb : b1 j <;> cases hw : w j <;> simp [hu, hb, hw]
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              change ((Finset.univ.filter (fun j : Fin (N1 s) => u1 j ≠ xor (b1 j) (eflip.symm w j))).card : ℝ) = _
              rw [hset]
            have hiff : (hammingDist u1 (fun j => xor (b1 j) (eflip.symm w j)) > tn) ↔
                (∑ j : Fin (N1 s), (if w j then (1 : ℝ) else 0)) > (tn : ℝ) := by
              rw [← hhd]; exact_mod_cast Iff.rfl
            rw [hpmf]; by_cases hc : (∑ j : Fin (N1 s), (if w j then (1 : ℝ) else 0)) > (tn : ℝ)
            · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
            · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
          rw [hsum_eq]
          -- Mean `∑ q j ≤ N1 * binaryConv p0 dc`, variance `∑ q j * (1 - q j) = N1 * p0 * (1 - p0)`.
          have hmean : ∑ j : Fin (N1 s), q j ≤ (N1 s : ℝ) * binaryConv p0 dc := by
            have hsum_q : ∑ j : Fin (N1 s), q j = (N1 s : ℝ) * p0 + (r1 : ℝ) * (1 - 2 * p0) := by
              have hpt : ∀ j : Fin (N1 s), q j = p0 + if u1 j ≠ b1 j then (1 - 2 * p0) else 0 := fun j => by
                dsimp [q]; split_ifs <;> ring
              simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have : (Finset.univ.filter (fun j : Fin (N1 s) => u1 j ≠ b1 j)).card = r1 := hφ1 b1
              rw [this]
            have hr1_le' : (r1 : ℝ) ≤ (N1 s : ℝ) * dc := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) dc_pos.le)
            rw [hsum_q, binaryConv_p0_eq, one_sub_two_p0]
            nlinarith only [hr1_le', gam_pos]
          have hvar_q : ∑ j : Fin (N1 s), q j * (1 - q j) = (N1 s : ℝ) * (p0 * (1 - p0)) := by
            have hpt : ∀ j : Fin (N1 s), q j * (1 - q j) = p0 * (1 - p0) := fun j => by
              dsimp [q]; split_ifs <;> ring
            simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          -- Margin `t_margin = 10 * √(n * p0 * (1 - p0) / 2) ≤ tn - ∑ q j`.
          have hpv_pos : 0 < p0 * (1 - p0) := mul_pos p0_pos (by linarith only [p0_lt_half])
          have hnpv_pos : 0 < (n : ℝ) * p0 * (1 - p0) / 2 := by
            have h1 := mul_pos hn_pos hpv_pos
            have h2 : (n : ℝ) * (p0 * (1 - p0)) = (n : ℝ) * p0 * (1 - p0) := by ring
            linarith only [h1, h2]
          set t_marg : ℝ := 10 * Real.sqrt ((n : ℝ) * p0 * (1 - p0) / 2)
          have htm_pos : 0 < t_marg := mul_pos (by norm_num) (Real.sqrt_pos.mpr hnpv_pos)
          have htm_le : t_marg ≤ (tn : ℝ) - ∑ j : Fin (N1 s), q j := by
            have htn_gt : tn_real - 1 < (tn : ℝ) := Nat.sub_one_lt_floor _
            have hrt_big : (10 : ℝ) ≤ Real.sqrt ((n : ℝ) * p0 * (1 - p0) / 2) := by
              rw [Real.le_sqrt (by norm_num) hnpv_pos.le]
              have hn' : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_mil
              have hpv_ge : (1 / 8 : ℝ) ≤ p0 * (1 - p0) := by nlinarith only [p0_gt_quarter, p0_lt_half]
              have hmul : (1000000 : ℝ) * (1 / 8) ≤ (n : ℝ) * (p0 * (1 - p0)) :=
                mul_le_mul hn' hpv_ge (by norm_num) (by linarith only [hn'])
              have hrew : (n : ℝ) * (p0 * (1 - p0)) = (n : ℝ) * p0 * (1 - p0) := by ring
              linarith only [hmul, hrew]
            dsimp [t_marg]; linarith only [htn_gt, htn_real_ge, hmean, hrt_big]
          have hmono_ev : (∑ w : Fin (N1 s) → Bool,
              if (∑ j : Fin (N1 s), (if w j then (1 : ℝ) else 0)) > (tn : ℝ)
              then (bernProdDist q hq0 hq1).pmf w else 0) ≤
            ∑ w : Fin (N1 s) → Bool,
              if (∑ j : Fin (N1 s), ((if w j then (1 : ℝ) else 0) - q j)) > t_marg
              then (bernProdDist q hq0 hq1).pmf w else 0 := by
            refine Finset.sum_le_sum fun w _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; apply h2
              rw [Finset.sum_sub_distrib]; linarith only [h1, htm_le]
            · exact (bernProdDist q hq0 hq1).nonneg w
            · exact le_rfl
          have hcheb := chebyshev_bernProd q hq0 hq1 htm_pos
          refine le_trans hmono_ev (le_trans hcheb ?_)
          rw [hvar_q]
          have htm_sq : t_marg ^ 2 = 100 * ((n : ℝ) * p0 * (1 - p0) / 2) := by
            dsimp [t_marg]; rw [mul_pow, Real.sq_sqrt hnpv_pos.le]; ring
          rw [htm_sq]
          have hden_pos : 0 < 100 * ((n : ℝ) * p0 * (1 - p0) / 2) := mul_pos (by norm_num) hnpv_pos
          rw [div_le_iff₀ hden_pos]
          have hN1_bound : (N1 s : ℝ) ≤ (n : ℝ) * (11 / 20) := by
            have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 1000 := by
              nlinarith only [hsqrt_gt_1000, hsqrt_pos, Real.mul_self_sqrt hn_pos.le]
            linarith only [hN1_le, hsqrt_le]
          have hmul := mul_le_mul_of_nonneg_right hN1_bound hpv_pos.le
          have hrew : (n : ℝ) * (11 / 20) * (p0 * (1 - p0)) = (11 / 1000 : ℝ) * (100 * ((n : ℝ) * p0 * (1 - p0) / 2)) := by ring
          linarith only [hmul, hrew]
        have hstep : ∀ b1 : Fin (N1 s) → Bool,
            (∑ z1 : Fin (N1 s) → Bool,
              if hammingDist (C1 (φ1 b1)) (fun j => xor (b1 j) (z1 j)) > tn
              then (PBZ (N1 s)).pmf (b1, z1) else 0) ≤
            (ProbDist.uniform : ProbDist (Fin (N1 s) → Bool)).pmf b1 * (11 / 1000) := by
          intro b1
          have hfact : ∀ z1, (if hammingDist (C1 (φ1 b1)) (fun j => xor (b1 j) (z1 j)) > tn
              then (PBZ (N1 s)).pmf (b1, z1) else 0) =
              (ProbDist.uniform : ProbDist (Fin (N1 s) → Bool)).pmf b1 *
              (if hammingDist (C1 (φ1 b1)) (fun j => xor (b1 j) (z1 j)) > tn
              then (bernProdDist (fun _ : Fin (N1 s) => p0) (fun _ => p0_pos.le) (fun _ => by linarith only [p0_lt_half])).pmf z1
              else 0) := fun z1 => by split_ifs <;> simp [PBZ, ProbDist.prod]
          simp_rw [hfact, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (heach_b1 b1) (ProbDist.uniform.nonneg b1)
        calc (∑ b1 : Fin (N1 s) → Bool, ∑ z1 : Fin (N1 s) → Bool,
              if hammingDist (C1 (φ1 b1)) (fun j => xor (b1 j) (z1 j)) > tn
              then (PBZ (N1 s)).pmf (b1, z1) else 0)
            ≤ ∑ b1 : Fin (N1 s) → Bool, (ProbDist.uniform : ProbDist (Fin (N1 s) → Bool)).pmf b1 * (11 / 1000) :=
              Finset.sum_le_sum fun b1 _ => hstep b1
          _ = 11 / 1000 := by rw [← Finset.sum_mul, ProbDist.uniform.sum_one, one_mul]
      have htot_b0 : ∀ b0 : Fin (N0 s) → Bool,
          (∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool), (PBZ (N1 s)).pmf bz1 *
            if ((1 / (n : ℝ)) * ∑ i : Fin n,
              srcD.dist (recon s b0 bz1 i).1
                (dec_s (enc_s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) i)) > D0
            then (1 : ℝ) else 0) ≤ 12 / 1000 := fun b0 => by
        have h1 := hbad_le b0
        have h2 : (∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool),
            if ∃ u' : Fin L1, u' ≠ φ1 bz1.1 ∧ hBin u' = hBin (φ1 bz1.1) ∧
              hammingDist (C1 u') (fun j => xor (bz1.1 j) (bz1.2 j)) ≤ tn
            then (PBZ (N1 s)).pmf bz1 else 0) ≤ 1 / 1024 := le_trans hhBin hcoll_le
        linarith
      calc ∑ b0 : Fin (N0 s) → Bool, (1 / (2 : ℝ) ^ (N0 s)) * _
          ≤ ∑ _b0 : Fin (N0 s) → Bool, (1 / (2 : ℝ) ^ (N0 s)) * (12 / 1000) :=
            Finset.sum_le_sum fun b0 _ => mul_le_mul_of_nonneg_left (htot_b0 b0) (by positivity)
        _ = 12 / 1000 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hcard0 : (Fintype.card (Fin (N0 s) → Bool) : ℝ) = (2 : ℝ) ^ (N0 s) := by
              simp [Fintype.card_bool, Fintype.card_fin]
            rw [hcard0]; field_simp [(by positivity : (2 : ℝ) ^ (N0 s) ≠ 0)]
    · -- Not Mode B: check Mode A (`0 ≤ G s ∧ G s ≤ 3`) vs fallback!
      rw [ite_eq_right hB]
      by_cases hA : 0 ≤ G s ∧ G s ≤ 3
      · -- ==================== MODE A (`0 ≤ G s ≤ 3`) ====================
        rw [ite_eq_left hA]
        have hN0_ge : (n : ℝ) / 2 ≤ (N0 s : ℝ) := by rw [hN0_eq s]; nlinarith only [hA.1, hsqrt_pos]
        have hN1_le : (N1 s : ℝ) ≤ (n : ℝ) / 2 := by rw [hN1_eq s]; nlinarith only [hA.1, hsqrt_pos]
        have hN1_ge : (n : ℝ) / 2 - 2 * Real.sqrt (n : ℝ) ≤ (N1 s : ℝ) := by
          rw [hN1_eq s]; nlinarith only [hA.2, hsqrt_pos]
        have hN1_pos : 1 ≤ N1 s := by
          have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 1000 := by
            nlinarith only [hsqrt_gt_1000, hsqrt_pos, Real.mul_self_sqrt hn_pos.le]
          have hn' : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_mil
          have : (1 : ℝ) ≤ (N1 s : ℝ) := by linarith only [hN1_ge, hsqrt_le, hn']
          exact_mod_cast this
        -- Choose `K0` on `I0` to fit inside `Mn`.
        let K0_real : ℝ := (log2 (Mn : ℝ) - 2 * log2 ((n : ℝ) + 2) - h2Deriv (p0Minus / 2)) / r0Minus
        set K0 : ℕ := Nat.floor K0_real
        have hK0_real_bounds : (n : ℝ) / 10 ≤ K0_real ∧ K0_real ≤ (n : ℝ) * (4 / 10) := by
          have hover : 2 * log2 ((n : ℝ) + 2) + h2Deriv (p0Minus / 2) + 1 ≤ ε_slack * Real.sqrt (n : ℝ) := by
            have h1 : 2 * log2 ((n : ℝ) + 2) + h2Deriv (p0Minus / 2) + 1 ≤ Clog * log2 ((n : ℝ) + 2) := by
              dsimp [Clog]; nlinarith only [hlog2_n2_ge1, hB0_pos, hB1_pos, hr0_pos, h2Deriv_conv_dc_pos]
            exact le_trans h1 hlog_n
          have hlam_ge := lamStar_gt_half
          have hlam_le := lamStar_lt_one
          have h1md_gt : (2 / 5 : ℝ) < 1 - d0Minus := by linarith only [d0Minus_lt_three_fifths]
          have h1md_lt1 : 1 - d0Minus < 1 := by linarith only [p0Minus_pos, show d0Minus = 3 * p0Minus from rfl]
          have hr0_bounds : lamStar * (2 / 5) < r0Minus ∧ r0Minus < lamStar := by
            rw [r0Minus_eq]; constructor <;> nlinarith only [hlam_ge, h1md_gt, h1md_lt1]
          have hc1 : cRate * Real.sqrt (n : ℝ) ≤ (n : ℝ) * (lamStar / 8) / 100 := by
            have hlt0 : 100 * cRate / (lamStar / 8) < Real.sqrt (n : ℝ) :=
              lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hsqrt_gt_Rbig
            have hlt : 100 * cRate < Real.sqrt (n : ℝ) * (lamStar / 8) :=
              (div_lt_iff₀ (by linarith only [hlam_ge])).mp hlt0
            have hmul := mul_lt_mul_of_pos_right hlt hsqrt_pos
            have hsq : Real.sqrt (n : ℝ) * (lamStar / 8) * Real.sqrt (n : ℝ) = (n : ℝ) * (lamStar / 8) := by
              rw [mul_right_comm, Real.mul_self_sqrt hn_pos.le]
            linarith only [hmul, hsq]
          have heps_le : ε_slack * Real.sqrt (n : ℝ) ≤ (n : ℝ) * (lamStar / 8) / 100 := by
            have h1 : ε_slack ≤ tau / 1000 := min_le_left _ _
            have h2 : tau / 1000 ≤ cRate := by dsimp [cRate]; linarith only [tau_pos]
            nlinarith only [h1, h2, hc1, hsqrt_pos]
          constructor
          · dsimp [K0_real]; rw [le_div_iff₀ hr0_pos]
            have hlo : (n : ℝ) * (lamStar / 8) * (98 / 100) ≤
                log2 (Mn : ℝ) - 2 * log2 ((n : ℝ) + 2) - h2Deriv (p0Minus / 2) := by
              dsimp [expM] at hlog2_Mn_ge; linarith only [hlog2_Mn_ge, hover, hc1, heps_le]
            nlinarith only [hlo, hr0_bounds.2, hn_pos, hlam_ge]
          · dsimp [K0_real]; rw [div_le_iff₀ hr0_pos]
            have hhi : log2 (Mn : ℝ) - 2 * log2 ((n : ℝ) + 2) - h2Deriv (p0Minus / 2) ≤ (n : ℝ) * (lamStar / 8) := by
              dsimp [expM] at hlog2_Mn_le
              nlinarith only [hlog2_Mn_le, hcRate_pos, hsqrt_pos, hlog2_n2_ge1, hB0_pos]
            nlinarith only [hhi, hr0_bounds.1, hn_pos, hlam_ge]
        have hK0_pos : 1 ≤ K0 := by
          have hn' : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_mil
          have : (1 : ℝ) ≤ K0_real := by linarith only [hK0_real_bounds.1, hn']
          exact Nat.floor_pos.mpr this
        have hK0_le_N0 : K0 ≤ N0 s := by
          have h1 : (K0 : ℝ) ≤ K0_real := Nat.floor_le (by linarith only [hK0_real_bounds.1, hn_pos])
          have h2 : (K0 : ℝ) ≤ (N0 s : ℝ) := by linarith only [h1, hK0_real_bounds.2, hN0_ge, hn_pos]
          exact_mod_cast h2
        have hK0_p0m : 2 ≤ (K0 : ℝ) * p0Minus := by
          have h1 : 200 / p0Minus < Real.sqrt (n : ℝ) :=
            lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hsqrt_gt_Rbig
          have h2 : 200 < Real.sqrt (n : ℝ) * p0Minus := (div_lt_iff₀ p0Minus_pos).mp h1
          have h3 : (n : ℝ) * p0Minus > 200 * Real.sqrt (n : ℝ) := by
            have hmul := mul_lt_mul_of_pos_right h2 hsqrt_pos
            have hsq : Real.sqrt (n : ℝ) * p0Minus * Real.sqrt (n : ℝ) = (n : ℝ) * p0Minus := by
              rw [mul_right_comm, Real.mul_self_sqrt hn_pos.le]
            linarith only [hmul, hsq]
          have h4 : (n : ℝ) / 10 - 1 < (K0 : ℝ) := by linarith only [Nat.sub_one_lt_floor K0_real, hK0_real_bounds.1]
          have hn' : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_mil
          nlinarith only [h3, h4, hn', hsqrt_gt_1000, p0Minus_pos]
        set r0 : ℕ := Nat.floor ((K0 : ℝ) * p0Minus)
        obtain ⟨hr0_le, hgap0⟩ := binaryEntropy_floor_gap p0Minus_pos p0Minus_lt_half.le hK0_p0m
        obtain ⟨L0, C0cov, φ0, hL0_pos, hL0_log, hφ0⟩ := sphere_covering_with_log_bound hK0_pos hr0_le
        have hL0_le_Mn : L0 ≤ Mn := by
          have hK0_le_n : (K0 : ℝ) ≤ (n : ℝ) := by
            have : K0 ≤ n := by have := hN0_add_N1 s; omega
            exact_mod_cast this
          have hlog_le : log2 ((K0 : ℝ) + 2) ≤ log2 ((n : ℝ) + 2) :=
            log2_le_log2 (by linarith only [Nat.cast_nonneg (α := ℝ) K0]) (by linarith only [hK0_le_n])
          have hK0_le_real : (K0 : ℝ) ≤ K0_real := Nat.floor_le (by linarith only [hK0_real_bounds.1, hn_pos])
          have hlogL0 : log2 (L0 : ℝ) ≤ log2 (Mn : ℝ) := by
            have h1 : (K0 : ℝ) * r0Minus ≤ log2 (Mn : ℝ) - 2 * log2 ((n : ℝ) + 2) - h2Deriv (p0Minus / 2) :=
              (le_div_iff₀ hr0_pos).mp hK0_le_real
            have hdef : 1 - binaryEntropy p0Minus = r0Minus := rfl
            rw [hdef] at hgap0
            linarith only [hL0_log, hgap0, hlog_le, h1]
          by_contra hgt; push Not at hgt
          have hlt := log2_lt_log2 (Nat.cast_pos.mpr hMn_pos) (by exact_mod_cast hgt : (Mn : ℝ) < (L0 : ℝ))
          linarith only [hlogL0, hlt]
        -- Mode A encoder & decoder: encode first `K0` coords of `I0`, leave `I1` uncoded (`Y'`).
        let enc_s : (Fin n → Fin 4) → Fin Mn := fun x =>
          let b0 := getB0 x
          let m0 := φ0 (fun k : Fin K0 => b0 ⟨k.val, lt_of_lt_of_le k.isLt hK0_le_N0⟩)
          ⟨m0.val, lt_of_lt_of_le m0.isLt hL0_le_Mn⟩
        let dec_s : Fin Mn → (Fin n → Fin 3) → (Fin n → Fin 3) := fun m y i =>
          if hs : s i = false then
            let j := (e0 s).symm ⟨i, hs⟩
            if hj : j.val < K0 then
              if hm0 : m.val < L0 then
                if C0cov ⟨m.val, hm0⟩ ⟨j.val, hj⟩ then 1 else 0
              else 2
            else 2
          else
            if yBit (y i) then 1 else 0
        refine ⟨enc_s, dec_s, ?_⟩
        dsimp only
        -- Show: whenever `N1 * p0 - ∑ z1 ≥ 0.044 * √(N1 * p0 * (1 - p0))`, distortion `≤ n * D0`!
        set σ1 : ℝ := Real.sqrt ((N1 s : ℝ) * p0 * (1 - p0))
        have hok_A : ∀ (b0 : Fin (N0 s) → Bool) (bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool)),
            (N1 s : ℝ) * p0 - (∑ j : Fin (N1 s), (if bz1.2 j then (1 : ℝ) else 0)) ≥ (44 / 1000 : ℝ) * σ1 →
            ((1 / (n : ℝ)) * ∑ i : Fin n,
              srcD.dist (recon s b0 bz1 i).1
                (dec_s (enc_s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) i)) ≤ D0 := by
          intro b0 bz1 hgoodZ
          rw [one_div, inv_mul_le_iff₀ hn_pos, hdist_split_block]
          set m0 := φ0 (fun k : Fin K0 => b0 ⟨k.val, lt_of_lt_of_le k.isLt hK0_le_N0⟩)
          have hI0_sum : (∑ j : Fin (N0 s), w0 * d0Unscaled (b0 j)
              (dec_s (enc_s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) (e0 s j).1)) =
              3 * w0 * (r0 : ℝ) + w0 * ((N0 s - K0 : ℕ) : ℝ) := by
            have hout : ∀ j : Fin (N0 s),
                dec_s (enc_s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) (e0 s j).1 =
                if hj : j.val < K0 then (if C0cov m0 ⟨j.val, hj⟩ then 1 else 0) else 2 := by
              intro j
              have hs : s (e0 s j).1 = false := (e0 s j).2
              dsimp only [dec_s, enc_s]; rw [dite_eq_left hs, hgetB0]
              have hidx : (e0 s).symm ⟨(e0 s j).1, hs⟩ = j := by
                have : (⟨(e0 s j).1, hs⟩ : {k : Fin n // s k = false}) = e0 s j := Subtype.ext rfl
                rw [this, Equiv.symm_apply_apply]
              rw [hidx]
              by_cases hj : j.val < K0
              · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left m0.isLt]
              · rw [dite_eq_right hj, dite_eq_right hj]
            simp_rw [hout]
            rw [hd0_code K0 hK0_le_N0 (C0cov m0) b0, hφ0]
          have hI1_sum : (∑ j : Fin (N1 s), (C0 + d1Unscaled (bz1.1 j)
              (dec_s (enc_s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) (e1 s j).1))) =
              C0 * (N1 s : ℝ) + ∑ j : Fin (N1 s), (if bz1.2 j then (1 : ℝ) else 0) := by
            have hout : ∀ j : Fin (N1 s),
                d1Unscaled (bz1.1 j)
                  (dec_s (enc_s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) (e1 s j).1) =
                if bz1.2 j then (1 : ℝ) else 0 := by
              intro j
              have hs1 : s (e1 s j).1 = true := (e1 s j).2
              have hs0 : ¬ (s (e1 s j).1 = false) := by rw [hs1]; decide
              dsimp only [dec_s]; rw [dif_neg hs0]
              have hyj : yBit (recon s b0 bz1 (e1 s j).1).2 = xor (bz1.1 j) (bz1.2 j) := by
                have := congrFun (hgetY1 b0 bz1) j; exact this
              rw [hyj]
              cases bz1.1 j <;> cases bz1.2 j <;> simp [d1Unscaled]
            simp_rw [hout, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; ring
          rw [hI0_sum, hI1_sum]
          -- Multiply excess distortion by `lam1 > 0` and verify `≤ 0`!
          suffices hmul : lam1 * (3 * w0 * (r0 : ℝ) + w0 * ((N0 s - K0 : ℕ) : ℝ) +
              (C0 * (N1 s : ℝ) + ∑ j : Fin (N1 s), (if bz1.2 j then (1 : ℝ) else 0)) - (n : ℝ) * D0) ≤ 0 by
            nlinarith only [hmul, lam1_pos]
          have hr0_le' : (r0 : ℝ) ≤ (K0 : ℝ) * p0Minus := Nat.floor_le (by positivity)
          have hsub_cast : ((N0 s - K0 : ℕ) : ℝ) = (N0 s : ℝ) - (K0 : ℝ) := Nat.cast_sub hK0_le_N0
          have hK0_gt : K0_real - 1 < (K0 : ℝ) := Nat.sub_one_lt_floor _
          have hK0_r0 : expM - (2 * log2 ((n : ℝ) + 2) + h2Deriv (p0Minus / 2) + r0Minus + 1) ≤
              (K0 : ℝ) * r0Minus := by
            have h1 : K0_real * r0Minus = log2 (Mn : ℝ) - 2 * log2 ((n : ℝ) + 2) - h2Deriv (p0Minus / 2) := by
              dsimp [K0_real]; field_simp [hr0_pos.ne']
            nlinarith only [h1, hK0_gt, hlog2_Mn_ge, hr0_pos]
          have hover : 2 * log2 ((n : ℝ) + 2) + h2Deriv (p0Minus / 2) + r0Minus + 1 ≤
              (tau / 1000) * Real.sqrt (n : ℝ) := by
            have h1 : 2 * log2 ((n : ℝ) + 2) + h2Deriv (p0Minus / 2) + r0Minus + 1 ≤ Clog * log2 ((n : ℝ) + 2) := by
              dsimp [Clog]; nlinarith only [hlog2_n2_ge1, hB0_pos, hB1_pos, hr0_pos, h2Deriv_conv_dc_pos]
            have h2 : ε_slack ≤ tau / 1000 := min_le_left _ _
            nlinarith only [h1, h2, hlog_n, hsqrt_pos]
          -- Compare `lam1 * (44 / 1000) * σ1` with `Real.sqrt n * (tau * G s + cRate + tau / 1000)`.
          have hmargin : Real.sqrt (n : ℝ) * (tau * G s + cRate + tau / 1000) ≤
              lam1 * ((44 / 1000 : ℝ) * σ1) := by
            have htau_sigA : tau < (1401 / 100000 : ℝ) * sigA := by
              have h1 := sigA_over_sigB
              have h2 : (99999 : ℝ) ≤ (1 - gam ^ 2) / gam := by unfold gam; norm_num
              have h3 : (99999 : ℝ) * sigB < sigA := by nlinarith only [h1, h2, sigB_pos]
              have htau : tau = 1400 * sigB := rfl
              nlinarith only [h3, htau, sigB_pos, sigA_pos]
            have hN1_ratio : (n : ℝ) * (99 / 200) ≤ (N1 s : ℝ) := by
              have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 1000 := by
                nlinarith only [hsqrt_gt_1000, hsqrt_pos, Real.mul_self_sqrt hn_pos.le]
              linarith only [hN1_ge, hsqrt_le]
            have hσ1_ge : (99 / 100 : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (p0 * (1 - p0) / 2)) ≤ σ1 := by
              have hsq_le : ((99 / 100 : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (p0 * (1 - p0) / 2))) ^ 2 ≤
                  (N1 s : ℝ) * p0 * (1 - p0) := by
                have hpv : 0 ≤ p0 * (1 - p0) / 2 := by nlinarith only [p0_pos, p0_lt_half]
                rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hpv]
                nlinarith only [hpv, hN1_ratio]
              have hnn : 0 ≤ (99 / 100 : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (p0 * (1 - p0) / 2)) := by positivity
              have hN1pv_nn : 0 ≤ (N1 s : ℝ) * p0 * (1 - p0) :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) p0_pos.le) (by linarith only [p0_lt_half])
              exact (Real.le_sqrt hnn hN1pv_nn).mpr hsq_le
            have hlam_σ1 : (99 / 100 : ℝ) * (Real.sqrt (n : ℝ) * sigA) ≤ lam1 * σ1 := by
              unfold sigA
              have := mul_le_mul_of_nonneg_left hσ1_ge lam1_pos.le
              linarith only [this]
            dsimp [cRate]
            have h1 : tau * G s + tau / 400 + tau / 1000 ≤ (30035 / 10000 : ℝ) * tau := by
              nlinarith only [hA.2, tau_pos]
            have h2 : (30035 / 10000 : ℝ) * tau ≤ (43 / 1000 : ℝ) * sigA := by
              nlinarith only [htau_sigA, tau_pos, sigA_pos]
            have h3 : Real.sqrt (n : ℝ) * (tau * G s + tau / 400 + tau / 1000) ≤
                Real.sqrt (n : ℝ) * ((43 / 1000 : ℝ) * sigA) :=
              mul_le_mul_of_nonneg_left (le_trans h1 h2) hsqrt_pos.le
            nlinarith only [h3, hlam_σ1, hsqrt_pos, sigA_pos]
          have hcore : lam1 * (3 * w0 * (r0 : ℝ) + w0 * ((N0 s : ℝ) - (K0 : ℝ)) +
              C0 * (N1 s : ℝ) + ∑ j : Fin (N1 s), (if bz1.2 j then (1 : ℝ) else 0) - (n : ℝ) * D0) ≤
              Real.sqrt (n : ℝ) * (tau * G s + cRate + tau / 1000) -
                lam1 * ((N1 s : ℝ) * p0 - ∑ j : Fin (N1 s), (if bz1.2 j then (1 : ℝ) else 0)) := by
            have hstep1 : lam1 * (3 * w0 * (r0 : ℝ) + w0 * ((N0 s : ℝ) - (K0 : ℝ))) ≤
                lamStar * (N0 s : ℝ) - (K0 : ℝ) * r0Minus := by
              have h1 : 3 * w0 * (r0 : ℝ) + w0 * ((N0 s : ℝ) - (K0 : ℝ)) ≤
                  w0 * (N0 s : ℝ) - (K0 : ℝ) * (w0 * (1 - d0Minus)) := by
                unfold d0Minus; nlinarith only [hr0_le', w0_pos]
              have h2 := mul_le_mul_of_nonneg_left h1 lam1_pos.le
              have h3 : lam1 * (w0 * (N0 s : ℝ) - (K0 : ℝ) * (w0 * (1 - d0Minus))) =
                  lamStar * (N0 s : ℝ) - (K0 : ℝ) * r0Minus := by
                rw [← hlam_w0, ← hlam_w0_1md]; ring
              linarith only [h2, h3]
            have hlin := hlin_ident s
            dsimp [expM] at hK0_r0
            linarith only [hstep1, hlin, hK0_r0, hover]
          rw [hsub_cast]
          have hgoodZ' : lam1 * ((44 / 1000 : ℝ) * σ1) ≤
              lam1 * ((N1 s : ℝ) * p0 - ∑ j : Fin (N1 s), (if bz1.2 j then (1 : ℝ) else 0)) :=
            mul_le_mul_of_nonneg_left hgoodZ lam1_pos.le
          linarith
        -- Apply 4th-moment Paley–Zygmund (`paley_zygmund_binom`) at `t = 44 / 1000`!
        have hpz := paley_zygmund_binom hN1_pos p0_gt_quarter.le p0_lt_half.le (t := 44 / 1000)
          (by norm_num) (by
            have hrt3 : Real.sqrt 3 < 174 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
            have hpos : 0 < 2 * Real.sqrt 3 := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
            rw [le_div_iff₀ hpos]; linarith)
        have h55 : (55 / 1000 : ℝ) ≤ (1 / (2 * Real.sqrt 3) - 44 / 1000) ^ 2 := by
          have hrt3 : Real.sqrt 3 < 174 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          have hpos : 0 < 2 * Real.sqrt 3 := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
          have h1 : (287 / 1000 : ℝ) < 1 / (2 * Real.sqrt 3) := by
            rw [lt_div_iff₀ hpos]; linarith only [hrt3]
          nlinarith only [h1]
        have hbad_b0 : ∀ b0 : Fin (N0 s) → Bool,
            (∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool), (PBZ (N1 s)).pmf bz1 *
              if ((1 / (n : ℝ)) * ∑ i : Fin n,
                srcD.dist (recon s b0 bz1 i).1
                  (dec_s (enc_s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) i)) > D0
              then (1 : ℝ) else 0) ≤ 1 - 55 / 1000 := by
          intro b0
          have hcompl : (∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool), (PBZ (N1 s)).pmf bz1 *
              if ((1 / (n : ℝ)) * ∑ i : Fin n,
                srcD.dist (recon s b0 bz1 i).1
                  (dec_s (enc_s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) i)) > D0
              then (1 : ℝ) else 0) +
            (∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool),
              if (N1 s : ℝ) * p0 - (∑ j : Fin (N1 s), (if bz1.2 j then (1 : ℝ) else 0)) ≥ (44 / 1000 : ℝ) * σ1
              then (PBZ (N1 s)).pmf bz1 else 0) ≤ 1 := by
            trans (∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool), (PBZ (N1 s)).pmf bz1)
            · rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun bz1 _ => ?_
              by_cases hgood : (N1 s : ℝ) * p0 - (∑ j : Fin (N1 s), (if bz1.2 j then (1 : ℝ) else 0)) ≥ (44 / 1000 : ℝ) * σ1
              · rw [ite_eq_right (not_lt.mpr (hok_A b0 bz1 hgood)), ite_eq_left hgood]; simp
              · rw [ite_eq_right hgood, add_zero]
                split_ifs <;> linarith [(PBZ (N1 s)).nonneg bz1]
            · exact (PBZ (N1 s)).sum_one.le
          have hgood_prob : (55 / 1000 : ℝ) ≤
              ∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool),
                if (N1 s : ℝ) * p0 - (∑ j : Fin (N1 s), (if bz1.2 j then (1 : ℝ) else 0)) ≥ (44 / 1000 : ℝ) * σ1
                then (PBZ (N1 s)).pmf bz1 else 0 := by
            rw [Fintype.sum_prod_type]
            have hfact : ∀ b1 : Fin (N1 s) → Bool,
                (∑ z1 : Fin (N1 s) → Bool,
                  if (N1 s : ℝ) * p0 - (∑ j : Fin (N1 s), (if z1 j then (1 : ℝ) else 0)) ≥ (44 / 1000 : ℝ) * σ1
                  then (PBZ (N1 s)).pmf (b1, z1) else 0) =
                (ProbDist.uniform : ProbDist (Fin (N1 s) → Bool)).pmf b1 *
                (∑ z1 : Fin (N1 s) → Bool,
                  if (N1 s : ℝ) * p0 - (∑ j : Fin (N1 s), (if z1 j then (1 : ℝ) else 0)) ≥ (44 / 1000 : ℝ) * σ1
                  then (bernProdDist (fun _ : Fin (N1 s) => p0) (fun _ => p0_pos.le) (fun _ => by linarith [p0_lt_half])).pmf z1
                  else 0) := fun b1 => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z1 _ => ?_
              split_ifs <;> simp [PBZ, ProbDist.prod]
            simp_rw [hfact, ← Finset.sum_mul, ProbDist.uniform.sum_one, one_mul]
            exact le_trans h55 hpz
          linarith
        calc ∑ b0 : Fin (N0 s) → Bool, (1 / (2 : ℝ) ^ (N0 s)) * _
            ≤ ∑ _b0 : Fin (N0 s) → Bool, (1 / (2 : ℝ) ^ (N0 s)) * (1 - 55 / 1000) :=
              Finset.sum_le_sum fun b0 _ => mul_le_mul_of_nonneg_left (hbad_b0 b0) (by positivity)
          _ = 1 - 55 / 1000 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have hcard0 : (Fintype.card (Fin (N0 s) → Bool) : ℝ) = (2 : ℝ) ^ (N0 s) := by
                simp [Fintype.card_bool, Fintype.card_fin]
              rw [hcard0]; field_simp [(by positivity : (2 : ℝ) ^ (N0 s) ≠ 0)]
      · -- ==================== FALLBACK (outside lucky/unlucky bands) ====================
        rw [ite_eq_right hA]
        refine ⟨fun _ => ⟨0, hMn_pos⟩, fun _ _ _ => 0, ?_⟩
        dsimp only
        calc ∑ b0 : Fin (N0 s) → Bool, (1 / (2 : ℝ) ^ (N0 s)) * _
            ≤ ∑ _b0 : Fin (N0 s) → Bool, (1 / (2 : ℝ) ^ (N0 s)) * 1 := by
              refine Finset.sum_le_sum fun b0 _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc _ ≤ ∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool), (PBZ (N1 s)).pmf bz1 * 1 :=
                    Finset.sum_le_sum fun bz1 _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ((PBZ (N1 s)).nonneg bz1)
                _ = 1 := by simp [(PBZ (N1 s)).sum_one]
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
              have hcard0 : (Fintype.card (Fin (N0 s) → Bool) : ℝ) = (2 : ℝ) ^ (N0 s) := by
                simp [Fintype.card_bool, Fintype.card_fin]
              rw [hcard0]; field_simp [(by positivity : (2 : ℝ) ^ (N0 s) ≠ 0)]
  -- Assemble global deterministic `(enc, dec)` from the family `(enc_s, dec_s)`!
  let enc_fam : (Fin n → Bool) → (Fin n → Fin 4) → Fin Mn := fun s => Classical.choose (hcond_code s)
  let dec_fam : (Fin n → Bool) → Fin Mn → (Fin n → Fin 3) → Fin n → Fin 3 :=
    fun s => Classical.choose (Classical.choose_spec (hcond_code s))
  have hspec_fam : ∀ s : Fin n → Bool,
      (∑ b0 : Fin (N0 s) → Bool, (1 / (2 : ℝ) ^ (N0 s)) *
        ∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool), (PBZ (N1 s)).pmf bz1 *
          if ((1 / (n : ℝ)) * ∑ i : Fin n,
            srcD.dist (recon s b0 bz1 i).1
              (dec_fam s (enc_fam s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) i)) > D0
          then (1 : ℝ) else 0) ≤
      if -20 ≤ G s ∧ G s ≤ -(1 / 100 : ℝ) then 12 / 1000
      else if 0 ≤ G s ∧ G s ≤ 3 then 1 - 55 / 1000
      else 1 := fun s => Classical.choose_spec (Classical.choose_spec (hcond_code s))
  let enc : (Fin n → Fin 4) → Fin Mn := fun x => enc_fam (fun i => xS (x i)) x
  let dec : Fin Mn → (Fin n → Fin 3) → Fin n → Fin 3 := fun m y => dec_fam (fun i => yS (y i)) m y
  -- Verify `excessProb ≤ 1 / 2`!
  have hexcess :
      (∑ xy : Fin n → Fin 4 × Fin 3,
        if ((1 / (n : ℝ)) * ∑ i : Fin n,
          srcD.dist (xy i).1 (dec (enc (fun j => (xy j).1)) (fun j => (xy j).2) i)) > D0
        then ∏ i : Fin n, srcP.pmf (xy i) else 0) ≤ (1 : ℝ) / 2 := by
    have hrew : (∑ xy : Fin n → Fin 4 × Fin 3,
        if ((1 / (n : ℝ)) * ∑ i : Fin n,
          srcD.dist (xy i).1 (dec (enc (fun j => (xy j).1)) (fun j => (xy j).2) i)) > D0
        then ∏ i : Fin n, srcP.pmf (xy i) else 0) =
      ∑ xy : Fin n → Fin 4 × Fin 3, (∏ i : Fin n, srcP.pmf (xy i)) *
        (if ((1 / (n : ℝ)) * ∑ i : Fin n,
          srcD.dist (xy i).1 (dec (enc (fun j => (xy j).1)) (fun j => (xy j).2) i)) > D0
        then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun xy _ => by split_ifs <;> ring
    rw [hrew, srcP_block_factorization]
    have hs_agree : ∀ (s : Fin n → Bool) (b0 : Fin (N0 s) → Bool)
        (bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool)),
        (fun i => xS (recon s b0 bz1 i).1) = s ∧ (fun i => yS (recon s b0 bz1 i).2) = s := by
      intro s b0 bz1
      constructor <;> (funext i; dsimp [recon]; by_cases h : s i = false)
      · rw [dite_eq_left h, h]; cases b0 _ <;> simp [mkX, xS]
      · rw [dite_eq_right h]; have h' : s i = true := by cases hh : s i <;> simp_all
        trans true
        · cases bz1.1 _ <;> simp [mkX, xS]
        · exact h'.symm
      · rw [dite_eq_left h, h]; simp [yS]
      · rw [dite_eq_right h]; have h' : s i = true := by cases hh : s i <;> simp_all
        trans true
        · cases xor (bz1.1 _) (bz1.2 _) <;> simp [mkY1, yS]
        · exact h'.symm
    have hstep_s : ∀ s : Fin n → Bool,
        (∑ b0 : Fin (N0 s) → Bool, (1 / (2 : ℝ) ^ (N0 s)) *
          ∑ bz1 : (Fin (N1 s) → Bool) × (Fin (N1 s) → Bool), (PBZ (N1 s)).pmf bz1 *
            if ((1 / (n : ℝ)) * ∑ i : Fin n,
              srcD.dist (recon s b0 bz1 i).1
                (dec (enc (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) i)) > D0
            then (1 : ℝ) else 0) ≤
        if -20 ≤ G s ∧ G s ≤ -(1 / 100 : ℝ) then 12 / 1000
        else if 0 ≤ G s ∧ G s ≤ 3 then 1 - 55 / 1000
        else 1 := by
      intro s
      have heq : ∀ b0 bz1,
          dec (enc (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) =
          dec_fam s (enc_fam s (fun j => (recon s b0 bz1 j).1)) (fun j => (recon s b0 bz1 j).2) := by
        intro b0 bz1
        dsimp [dec, enc]
        rw [(hs_agree s b0 bz1).1, (hs_agree s b0 bz1).2]
      simp_rw [heq]
      exact hspec_fam s
    have hU_pmf : ∀ s : Fin n → Bool, (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf s = 1 / (2 : ℝ) ^ n :=
      fun _ => by simp [ProbDist.uniform]
    obtain ⟨hlucky, hunlucky⟩ := binom_half_lucky_unlucky hn1
    dsimp only at hlucky hunlucky
    have h1_rt : 1 / Real.sqrt (n : ℝ) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]; linarith [hsqrt_gt_1000]
    have htot : (∑ s : Fin n → Bool, (1 / (2 : ℝ) ^ n) *
        (if -20 ≤ G s ∧ G s ≤ -(1 / 100 : ℝ) then (12 / 1000 : ℝ)
        else if 0 ≤ G s ∧ G s ≤ 3 then 1 - 55 / 1000
        else 1)) ≤ 1 / 2 := by
      have hrewrite : ∀ s : Fin n → Bool,
          (1 / (2 : ℝ) ^ n) *
            (if -20 ≤ G s ∧ G s ≤ -(1 / 100 : ℝ) then (12 / 1000 : ℝ)
            else if 0 ≤ G s ∧ G s ≤ 3 then 1 - 55 / 1000
            else 1) =
          (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf s -
          (988 / 1000 : ℝ) * (if -20 ≤ G s ∧ G s ≤ -(1 / 100 : ℝ) then (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf s else 0) -
          (55 / 1000 : ℝ) * (if 0 ≤ G s ∧ G s ≤ 3 then (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf s else 0) := by
        intro s
        rw [← hU_pmf s]
        by_cases h1 : -20 ≤ G s ∧ G s ≤ -(1 / 100 : ℝ)
        · have hn2 : ¬ (0 ≤ G s ∧ G s ≤ 3) := by intro h; linarith only [h1.2, h.1]
          simp only [h1, hn2, and_self, ↓reduceIte]; ring
        · by_cases h2 : 0 ≤ G s ∧ G s ≤ 3
          · simp only [h1, h2, and_self, ↓reduceIte]; ring
          · simp only [h1, h2, ↓reduceIte]; ring
      simp_rw [hrewrite, Finset.sum_sub_distrib, ← Finset.mul_sum, ProbDist.uniform.sum_one]
      linarith
    calc ∑ s : Fin n → Bool, (1 / (2 : ℝ) ^ n) * _
        ≤ ∑ s : Fin n → Bool, (1 / (2 : ℝ) ^ n) *
            (if -20 ≤ G s ∧ G s ≤ -(1 / 100 : ℝ) then (12 / 1000 : ℝ)
            else if 0 ≤ G s ∧ G s ≤ 3 then 1 - 55 / 1000
            else 1) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hstep_s s) (by positivity)
      _ ≤ 1 / 2 := htot
  -- Conclude `wynerZivFiniteRate srcP srcD n D0 (1 / 2) ≤ log2 Mn / n ≤ lamStar / 8 - cRate / √n`!
  have hfin_le : wynerZivFiniteRate srcP srcD n D0 (1 / 2) ≤ log2 (Mn : ℝ) / (n : ℝ) := by
    unfold wynerZivFiniteRate
    refine csInf_le ⟨0, ?_⟩ ⟨Mn, enc, dec, hMn_pos, hexcess, rfl⟩
    rintro r ⟨M, _, _, hM, _, rfl⟩
    refine div_nonneg ?_ (Nat.cast_nonneg n)
    unfold log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM)) log_two_pos.le
  have hrate_le : log2 (Mn : ℝ) / (n : ℝ) ≤ lamStar / 8 - cRate / Real.sqrt (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have hmul : (lamStar / 8 - cRate / Real.sqrt (n : ℝ)) * (n : ℝ) = expM := by
      dsimp [expM]
      have h1 : cRate / Real.sqrt (n : ℝ) * (n : ℝ) = cRate * Real.sqrt (n : ℝ) := by
        calc cRate / Real.sqrt (n : ℝ) * (n : ℝ)
            = cRate / Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
                rw [Real.mul_self_sqrt hn_pos.le]
          _ = cRate * (Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by ring
          _ = cRate * Real.sqrt (n : ℝ) := by rw [div_self hsqrt_pos.ne', mul_one]
      rw [sub_mul, h1]; ring
    linarith [hlog2_Mn_le]
  exact le_trans hfin_le hrate_le

/-- **Disproof of `InfoTheory.Problems.NonAsymptoticLossyDispersion.Statement`.** -/
theorem disproof : ¬ InfoTheory.Problems.NonAsymptoticLossyDispersion.Statement := by
  intro hStmt
  obtain ⟨Vmin, Vmax, _, _, hlim⟩ := hStmt 4 3 3 (by norm_num) (by norm_num) (by norm_num)
    srcP srcD D0 src_isInterior
  have hhalf := hlim (1 / 2) (by norm_num) (by norm_num)
  dsimp only at hhalf
  rw [stdNormalQuantile_half, mul_zero] at hhalf
  obtain ⟨N1, _, hN1⟩ := hhalf (tau / 400) (by linarith [tau_pos])
  obtain ⟨N2, _, hN2⟩ := adaptive_code_beats_half
  let n := max (max N1 N2) 1
  have hn1 : N1 ≤ n := le_trans (le_max_left N1 N2) (le_max_left _ _)
  have hn2 : N2 ≤ n := le_trans (le_max_right N1 N2) (le_max_left _ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1 := hN1 n hn1
  have h2 := hN2 n hn2
  rw [src_wynerZivRate_eq, sub_zero] at h1
  have hle : Real.sqrt (n : ℝ) * (wynerZivFiniteRate srcP srcD n D0 (1 / 2) - lamStar / 8) ≤ -(tau / 400) := by
    have hsub : wynerZivFiniteRate srcP srcD n D0 (1 / 2) - lamStar / 8 ≤ -(tau / 400) / Real.sqrt (n : ℝ) := by
      rw [neg_div]; linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hsqrt_pos.le
    rwa [mul_div_cancel₀ _ hsqrt_pos.ne'] at hmul
  have habs := (abs_lt.mp h1).1
  linarith

end AdaptiveCodeAndDisproof

end InfoTheory.Solutions.NonAsymptoticLossyDispersion
