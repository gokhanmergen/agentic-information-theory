import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! Closed-form covariance and supporting rays for the three-user corner. -/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.GaussianMacFeedbackCorner

noncomputable section

def scale (B G : ℝ) : ℝ := (1+B*G)/(B+G)
def secondFactor (G : ℝ) : ℝ := (G^2-1)*(G+1)/(4*G)
def power₁ (B G : ℝ) : ℝ := (B^2-1)*scale B G^2
def power₂ (B G : ℝ) : ℝ := secondFactor G*scale B G^2
def off₁₂ (B G : ℝ) : ℝ := (B^2-1)*(G^2-1)*(1+B*G)/(2*(B+G)^2)
def off₂₃ (B G : ℝ) : ℝ := (G^2-1)*(G-1)*scale B G^2/(4*G)

/-- Covariance of the per-user inputs in units of the noise variance. -/
def covariance (B G : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![power₁ B G, off₁₂ B G, off₁₂ B G;
     off₁₂ B G, power₂ B G, off₂₃ B G;
     off₁₂ B G, off₂₃ B G, power₂ B G]

def quad (Q : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * u j * Q i j

def alpha (B G : ℝ) : ℝ := (B^2-1)/(1+B*G)
def kappa (B G : ℝ) : ℝ := (2*B^2*G+B*G^2-B*G-G-1)/((G+1)*(1+B*G))
def mu (B G : ℝ) : ℝ := (G^2-1)/(1+B*G)

/-- The five active cuts in source order. -/
def cut (i : Fin 5) : Finset (Fin 3) :=
  ![{0}, {0, 1}, {0, 2}, {1, 2}, univ] i

def predictor (B G : ℝ) (i : Fin 5) : Fin 3 → ℝ :=
  ![![1, -alpha B G, -alpha B G], ![1,1,-kappa B G], ![1,-kappa B G,1],
    ![-mu B G,1,1], ![1,1,1]] i

def cutFactor (B G : ℝ) (i : Fin 5) : ℝ :=
  ![B^2, B^2*G, B^2*G, G^2, B^2*G^2] i

variable {B G : ℝ}

theorem predictor_on_cut (i : Fin 5) (j : Fin 3) (h : j ∈ cut i) :
    predictor B G i j = 1 := by
  fin_cases i <;> fin_cases j <;> simp_all [cut, predictor]

private theorem add_pos_BG (hB : 1 ≤ B) (hG : 1 ≤ G) : 0 < B+G := by linarith
private theorem one_add_mul_pos (hB : 1 ≤ B) (hG : 1 ≤ G) : 0 < 1+B*G := by positivity

theorem cutFactor_pos (hB : 1 ≤ B) (hG : 1 ≤ G) (i : Fin 5) : 0 < cutFactor B G i := by
  fin_cases i <;> simp [cutFactor] <;> positivity

theorem tight_cut (hB : 1 < B) (hG : 1 < G) (i : Fin 5) :
    1 + quad (covariance B G) (predictor B G i) = cutFactor B G i := by
  have hBG := (add_pos_BG hB.le hG.le).ne'
  have hm := (one_add_mul_pos hB.le hG.le).ne'
  have hG₀ : G ≠ 0 := by positivity
  have hGp : G+1 ≠ 0 := by positivity
  fin_cases i <;>
    simp [quad, covariance, predictor, cutFactor, power₁, power₂, scale, secondFactor, off₁₂,
      off₂₃, alpha, kappa, mu, Fin.sum_univ_succ] <;>
    field_simp <;> ring

theorem predictor_orthogonal (hB : 1 < B) (hG : 1 < G) (i : Fin 5) (j : Fin 3)
    (hj : j ∉ cut i) : ∑ l, covariance B G j l * predictor B G i l = 0 := by
  have hBG := (add_pos_BG hB.le hG.le).ne'
  have hm := (one_add_mul_pos hB.le hG.le).ne'
  have hG₀ : G ≠ 0 := by positivity
  have hGp : G+1 ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;> simp [cut] at hj <;>
    simp [covariance, predictor, power₁, power₂, scale, secondFactor, off₁₂,
      off₂₃, alpha, kappa, mu, Fin.sum_univ_succ] <;> field_simp <;> ring

def F₁ (B G : ℝ) : ℝ := B^2*G+B*G^2-B*G-1
def F₂ (B G : ℝ) : ℝ := F₁ B G-B-G

theorem F₁_pos (hB : 1 < B) (hG : 1 < G) : 0 < F₁ B G := by
  let s := B-1
  let t := G-1
  have hs : 0 < s := sub_pos.mpr hB
  have ht : 0 < t := sub_pos.mpr hG
  have e : F₁ B G = s*s*t + s*t*t + s^2 + t^2 + 3*s*t + 2*s+2*t := by
    dsimp [F₁, s, t]
    ring
  rw [e]
  positivity

/-- The multipliers in active-cut order, with both symmetric two-user cuts. -/
def rayL (B G : ℝ) : Fin 5 → ℝ :=
  ![2*(1+B*G)^2, (B^2-1)*(G+1)*(1+B*G), (B^2-1)*(G+1)*(1+B*G),
    0, 2*G*(B^2-1)*F₁ B G]

def rayUAbove (B G : ℝ) : Fin 5 → ℝ :=
  ![0, B*(G+1)*(1+B*G), B*(G+1)*(1+B*G), 2*G*(1+B*G), 2*B*G*F₂ B G]

def rayUBelow (B G : ℝ) : Fin 5 → ℝ :=
  ![-2*(1+B*G)*F₂ B G, (B^2-1)*(B+G)*(G+1), (B^2-1)*(B+G)*(G+1),
    2*G*(B^2-1)*F₁ B G/B, 0]

def rayU (B G : ℝ) : Fin 5 → ℝ :=
  if 0 ≤ F₂ B G then rayUAbove B G else rayUBelow B G

def weight (y : Fin 5 → ℝ) (j : Fin 3) : ℝ :=
  ∑ i, if j ∈ cut i then y i else 0

theorem weight_first (y : Fin 5 → ℝ) : weight y 0 = y 0 + y 1 + y 2 + y 4 := by
  simp [weight, cut, Fin.sum_univ_succ]
  ring

theorem weight_second (y : Fin 5 → ℝ) : weight y 1 = y 1 + y 3 + y 4 := by
  simp [weight, cut, Fin.sum_univ_succ]
  ring

theorem weight_third (y : Fin 5 → ℝ) : weight y 2 = y 2 + y 3 + y 4 := by
  simp [weight, cut, Fin.sum_univ_succ]
  ring

def stationarity (B G : ℝ) (y : Fin 5 → ℝ) : Prop :=
  ∀ j l : Fin 3, j ≠ l →
    ∑ i, y i * predictor B G i j * predictor B G i l / cutFactor B G i = 0

private theorem stationarity_of_rows (hB : 1 < B) (hG : 1 < G) (y : Fin 5 → ℝ)
    (he : y 1 = y 2)
    (h₁ : -alpha B G * G^2 * y 0 + (1-kappa B G)*G*y 1 - mu B G*B^2*y 3+y 4 = 0)
    (h₂ : (alpha B G)^2 * G^2 * y 0 - 2*kappa B G*G*y 1+B^2*y 3+y 4 = 0) :
    stationarity B G y := by
  have hB₀ : B ≠ 0 := by positivity
  have hG₀ : G ≠ 0 := by positivity
  intro j l h
  fin_cases j <;> fin_cases l <;>
    simp_all [predictor, cutFactor, Fin.sum_univ_succ] <;>
    field_simp <;> first | linear_combination h₁ | linear_combination h₂

theorem stationary_L (hB : 1 < B) (hG : 1 < G) : stationarity B G (rayL B G) := by
  have hm := (one_add_mul_pos hB.le hG.le).ne'
  have hGp : G+1 ≠ 0 := by positivity
  apply stationarity_of_rows hB hG _ rfl <;>
    simp [rayL, F₁, alpha, kappa, mu] <;> field_simp <;> ring

private theorem stationary_UAbove (hB : 1 < B) (hG : 1 < G) :
    stationarity B G (rayUAbove B G) := by
  have hm := (one_add_mul_pos hB.le hG.le).ne'
  have hGp : G+1 ≠ 0 := by positivity
  apply stationarity_of_rows hB hG _ rfl <;>
    simp [rayUAbove, F₁, F₂, alpha, kappa, mu] <;> field_simp <;> ring

private theorem stationary_UBelow (hB : 1 < B) (hG : 1 < G) :
    stationarity B G (rayUBelow B G) := by
  have hm := (one_add_mul_pos hB.le hG.le).ne'
  have hGp : G+1 ≠ 0 := by positivity
  have hB₀ : B ≠ 0 := by positivity
  apply stationarity_of_rows hB hG _ rfl <;>
    simp [rayUBelow, F₁, F₂, alpha, kappa, mu] <;> field_simp <;> ring

theorem stationary_U (hB : 1 < B) (hG : 1 < G) : stationarity B G (rayU B G) := by
  unfold rayU
  split
  · exact stationary_UAbove hB hG
  · exact stationary_UBelow hB hG

private theorem sq_sub_one_pos {a : ℝ} (ha : 1 < a) : 0 < a^2-1 := by
  nlinarith [sq_nonneg (a-1)]

theorem rayL_nonneg (hB : 1 < B) (hG : 1 < G) (i : Fin 5) : 0 ≤ rayL B G i := by
  have hb := sq_sub_one_pos hB
  have hf := F₁_pos hB hG
  fin_cases i <;> simp [rayL] <;> positivity

theorem rayU_nonneg (hB : 1 < B) (hG : 1 < G) (i : Fin 5) : 0 ≤ rayU B G i := by
  have hb := sq_sub_one_pos hB
  have hf := F₁_pos hB hG
  unfold rayU
  split
  · fin_cases i <;> simp [rayUAbove] <;> positivity
  · rename_i h
    have hf₂ : 0 ≤ -F₂ B G := by linarith
    fin_cases i <;> simp [rayUBelow]
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h)
    all_goals positivity

theorem weight_first_L_pos (hB : 1 < B) (hG : 1 < G) : 0 < weight (rayL B G) 0 := by
  have hb := sq_sub_one_pos hB
  have hf := F₁_pos hB hG
  rw [weight_first]
  simp [rayL]
  positivity

theorem weight_first_U_pos (hB : 1 < B) (hG : 1 < G) : 0 < weight (rayU B G) 0 := by
  have hh : 0 < rayU B G 1 := by
    have hb := sq_sub_one_pos hB
    unfold rayU
    split <;> simp [rayUAbove, rayUBelow] <;> positivity
  rw [weight_first]
  linarith [rayU_nonneg hB hG 0, rayU_nonneg hB hG 2, rayU_nonneg hB hG 4]

def direction (y : Fin 5 → ℝ) : ℝ := weight y 1 / weight y 0
def lambdaL (B G : ℝ) : ℝ := direction (rayL B G)
def lambdaU (B G : ℝ) : ℝ := direction (rayU B G)

/-- Polynomial factor common to both comparisons of the supporting rays. -/
def orderPolynomial (B G : ℝ) : ℝ :=
  4*B^3*G^3-B^3*G^2-B^3*G+4*B^2*G^4-2*B^2*G^3+2*B^2*G^2
    -B*G^2+3*B*G-2*G^4+G^3+G^2-G+1

theorem orderPolynomial_pos (hB : 1 < B) (hG : 1 < G) :
    0 < orderPolynomial B G := by
  let s := B-1
  let t := G-1
  have hs : 0 < s := sub_pos.mpr hB
  have ht : 0 < t := sub_pos.mpr hG
  have e : orderPolynomial B G =
      4*s^3*t^3+11*s^3*t^2+9*s^3*t+2*s^3+4*s^2*t^4+26*s^2*t^3+
        53*s^2*t^2+41*s^2*t+10*s^2+8*s*t^4+40*s*t^3+72*s*t^2+
        56*s*t+16*s+2*t^4+11*t^3+22*t^2+20*t+8 := by
    dsimp [orderPolynomial, s, t]
    ring
  rw [e]
  positivity

theorem lambdaL_lt_lambdaU (hB : 1 < B) (hG : 1 < G) : lambdaL B G < lambdaU B G := by
  have hp := weight_first_L_pos hB hG
  have hq := weight_first_U_pos hB hG
  have hH := orderPolynomial_pos hB hG
  have hF := F₁_pos hB hG
  have hb := sq_sub_one_pos hB
  have hB₀ : B ≠ 0 := by positivity
  have h : 0 < weight (rayU B G) 1 * weight (rayL B G) 0 -
      weight (rayL B G) 1 * weight (rayU B G) 0 := by
    unfold rayU
    split
    · have e : weight (rayUAbove B G) 1 * weight (rayL B G) 0 -
          weight (rayL B G) 1 * weight (rayUAbove B G) 0 =
          2*B*(B*G+1)*orderPolynomial B G := by
        simp [weight_first, weight_second, rayL, rayUAbove, F₁, F₂, orderPolynomial]
        ring
      rw [e]
      positivity
    · have e : weight (rayUBelow B G) 1 * weight (rayL B G) 0 -
          weight (rayL B G) 1 * weight (rayUBelow B G) 0 =
          2*(B^2-1)*F₁ B G*orderPolynomial B G := by
        simp [weight_first, weight_second, rayL, rayUBelow, F₁, F₂, orderPolynomial]
        field_simp
        ring
      rw [e]
      positivity
  unfold lambdaL lambdaU direction
  exact (div_lt_div_iff₀ hp hq).2 (sub_pos.mp h)

theorem scale_ge_one (hB : 1 ≤ B) (hG : 1 ≤ G) : 1 ≤ scale B G := by
  apply (le_div_iff₀ (add_pos_BG hB hG)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hG)]

theorem scale_mono_left {B' : ℝ} (hB : 1 ≤ B) (hG : 1 ≤ G) (h : B ≤ B') :
    scale B G ≤ scale B' G := by
  apply (div_le_div_iff₀ (add_pos_BG hB hG) (add_pos_BG (hB.trans h) hG)).2
  have hG' : 0 ≤ G^2-1 := by nlinarith [sq_nonneg (G-1)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hG']

theorem scale_mono_right {G' : ℝ} (hB : 1 ≤ B) (hG : 1 ≤ G) (h : G ≤ G') :
    scale B G ≤ scale B G' := by
  have e (x y : ℝ) : scale x y = scale y x := by simp [scale, mul_comm, add_comm]
  rw [e B G, e B G']
  exact scale_mono_left hG hB h

theorem scale_lt_left {B' : ℝ} (hB : 1 ≤ B) (hG : 1 < G) (h : B < B') :
    scale B G < scale B' G := by
  apply (div_lt_div_iff₀ (add_pos_BG hB hG.le) (add_pos_BG (hB.trans h.le) hG.le)).2
  nlinarith only [mul_pos (sub_pos.mpr h) (sq_sub_one_pos hG)]

theorem scale_lt_right {G' : ℝ} (hB : 1 < B) (hG : 1 ≤ G) (h : G < G') :
    scale B G < scale B G' := by
  have e (x y : ℝ) : scale x y = scale y x := by simp [scale, mul_comm, add_comm]
  rw [e B G, e B G']
  exact scale_lt_left hG hB h

theorem secondFactor_ge_sub (hG : 1 ≤ G) : G-1 ≤ secondFactor G := by
  apply (le_div_iff₀ (by positivity : 0 < 4*G)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hG) (sq_nonneg (G-1))]

theorem secondFactor_pos (hG : 1 < G) : 0 < secondFactor G :=
  (sub_pos.mpr hG).trans_le (secondFactor_ge_sub hG.le)

theorem secondFactor_strictMonoOn : StrictMonoOn secondFactor (Set.Ici (1 : ℝ)) := by
  intro x hx y hy hxy
  change 1 ≤ x at hx
  change 1 ≤ y at hy
  have hx₀ : 0 < x := by positivity
  have hy₀ : 0 < y := by positivity
  have e (g : ℝ) (hg : 0 < g) : secondFactor g = (g-1/g)*(g+1)/4 := by
    unfold secondFactor
    field_simp [hg.ne']
  have hi := one_div_le_one_div_of_le hx₀ hxy.le
  have hd : x-1/x < y-1/y := by linarith
  have hnn : 0 ≤ x-1/x := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<1) hx
    linarith only [hx, h.trans_eq (one_div_one : 1 / (1 : ℝ) = 1)]
  rw [e x hx₀, e y hy₀]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hd
    (by linarith) hnn (by positivity)) (by norm_num)

theorem power₁_pos (hB : 1 < B) (hG : 1 ≤ G) : 0 < power₁ B G := by
  have hb := sq_sub_one_pos hB
  have hs : 0 < scale B G := lt_of_lt_of_le zero_lt_one (scale_ge_one hB.le hG)
  unfold power₁
  positivity

theorem power₂_pos (hB : 1 ≤ B) (hG : 1 < G) : 0 < power₂ B G := by
  have hg := secondFactor_pos hG
  have hs : 0 < scale B G := lt_of_lt_of_le zero_lt_one (scale_ge_one hB hG.le)
  unfold power₂
  positivity

theorem power₁_lt_left {B' : ℝ} (hB : 1 ≤ B) (hG : 1 ≤ G) (h : B < B') :
    power₁ B G < power₁ B' G := by
  have hc := scale_ge_one hB hG
  have hd := scale_mono_left hB hG h.le
  have hs : scale B G^2 ≤ scale B' G^2 := by
    exact pow_le_pow_left₀ (by linarith) hd _
  have hb : 0 ≤ B^2-1 := by nlinarith [sq_nonneg (B-1)]
  have ht : B^2-1 < B'^2-1 := by
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < B'+B by linarith)]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ht hs hb (sq_pos_of_pos (by linarith : 0 < scale B' G))

theorem power₁_mono_right {G' : ℝ} (hB : 1 ≤ B) (hG : 1 ≤ G) (h : G ≤ G') :
    power₁ B G ≤ power₁ B G' := by
  have hc := scale_ge_one hB hG
  have hd := scale_mono_right hB hG h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hd _)
    (by nlinarith [sq_nonneg (B-1)])

theorem power₁_lt_right {G' : ℝ} (hB : 1 < B) (hG : 1 ≤ G) (h : G < G') :
    power₁ B G < power₁ B G' := by
  have hc := scale_ge_one hB.le hG
  have hd := scale_lt_right hB hG h
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hd (by linarith) (by norm_num))
    (sq_sub_one_pos hB)

theorem power₂_lt_left {B' : ℝ} (hB : 1 ≤ B) (hG : 1 < G) (h : B < B') :
    power₂ B G < power₂ B' G := by
  have hc := scale_ge_one hB hG.le
  have hd := scale_lt_left hB hG h
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hd (by linarith) (by norm_num))
    (secondFactor_pos hG)

theorem power₂_lt_right {G' : ℝ} (hB : 1 ≤ B) (hG : 1 ≤ G) (h : G < G') :
    power₂ B G < power₂ B G' := by
  have hc := scale_ge_one hB hG
  have hd := scale_mono_right hB hG h.le
  have hs : scale B G^2 ≤ scale B G'^2 := pow_le_pow_left₀ (by linarith) hd _
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (secondFactor_strictMonoOn hG (hG.trans h.le) h)
    hs ((sub_nonneg.mpr hG).trans (secondFactor_ge_sub hG))
    (sq_pos_of_pos (by linarith : 0 < scale B G'))

theorem power_ratio (hB : 1 < B) (hG : 1 < G) :
    power₂ B G / power₁ B G = secondFactor G/(B^2-1) := by
  have h : scale B G ≠ 0 := (lt_of_lt_of_le zero_lt_one (scale_ge_one hB.le hG.le)).ne'
  have hb : B^2-1 ≠ 0 := (sq_sub_one_pos hB).ne'
  unfold power₁ power₂
  field_simp

def ratioB (ρ g : ℝ) : ℝ := Real.sqrt (1+secondFactor g/ρ)

private theorem ratioB_square {ρ : ℝ} (hρ : 0 < ρ) (hG : 1 ≤ G) :
    ratioB ρ G ^ 2 = 1+secondFactor G/ρ :=
  Real.sq_sqrt (by positivity [(sub_nonneg.mpr hG).trans (secondFactor_ge_sub hG)])

private theorem ratioB_ge_one {ρ : ℝ} (hρ : 0 < ρ) (hG : 1 ≤ G) :
    1 ≤ ratioB ρ G := by
  rw [← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  have hs := (sub_nonneg.mpr hG).trans (secondFactor_ge_sub hG)
  linarith [div_nonneg hs hρ.le]

private theorem ratioB_strictMonoOn {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMonoOn (ratioB ρ) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hs : 0 ≤ secondFactor x := (sub_nonneg.mpr hx).trans (secondFactor_ge_sub hx)
  apply Real.sqrt_lt_sqrt (by positivity)
  linarith [div_lt_div_of_pos_right (secondFactor_strictMonoOn hx hy hxy) hρ]

private theorem ratioPower_strictMonoOn {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMonoOn (fun g => power₁ (ratioB ρ g) g) (Set.Ici 1) := by
  intro x hx y hy hxy
  exact (power₁_lt_left (ratioB_ge_one hρ hx) hx (ratioB_strictMonoOn hρ hx hy hxy)).trans_le
    (power₁_mono_right (ratioB_ge_one hρ hy) hx hxy.le)

private theorem continuousOn_ratioPower (ρ : ℝ) :
    ContinuousOn (fun g => power₁ (ratioB ρ g) g) (Set.Ici 1) := by
  have h (g : ℝ) (hg : g ∈ Set.Ici (1 : ℝ)) : 0 < g := lt_of_lt_of_le zero_lt_one hg
  have hs : ContinuousOn secondFactor (Set.Ici 1) := by
    unfold secondFactor
    fun_prop (disch := exact fun x hx => (mul_pos (by norm_num : (0 : ℝ) < 4) (h x hx)).ne')
  have hb : ContinuousOn (ratioB ρ) (Set.Ici 1) := by
    unfold ratioB
    exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (hs.div_const _))
  have hz : ∀ g ∈ Set.Ici (1:ℝ), ratioB ρ g + g ≠ 0 := fun g hg =>
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (h g hg)).ne'
  unfold power₁ scale
  fun_prop (disch := exact hz)

theorem existsUnique_powers {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    ∃! bg : ℝ × ℝ, 1 < bg.1 ∧ 1 < bg.2 ∧
      power₁ bg.1 bg.2 = p₁ ∧ power₂ bg.1 bg.2 = p₂ := by
  let ρ := p₂/p₁
  have hρ : 0 < ρ := by positivity
  let f := fun g => power₁ (ratioB ρ g) g
  let t := p₁*ρ+2
  have ht : 1 < t := by dsimp [t]; nlinarith [mul_pos hp₁ hρ]
  have hf₁ : f 1 = 0 := by norm_num [f, ratioB, secondFactor, power₁, scale]
  have hf₂ : p₁ ≤ f t := by
    have hg := secondFactor_ge_sub ht.le
    have hs : 1 ≤ scale (ratioB ρ t) t := scale_ge_one (ratioB_ge_one hρ ht.le) ht.le
    have hs' : 1 ≤ scale (ratioB ρ t) t^2 := by nlinarith [sq_nonneg (scale (ratioB ρ t) t - 1)]
    have hp : p₁ ≤ secondFactor t / ρ := by
      apply (le_div_iff₀ hρ).2
      dsimp [t] at hg
      linarith
    change _ ≤ (ratioB ρ t^2-1)*scale (ratioB ρ t) t^2
    rw [ratioB_square hρ ht.le, add_sub_cancel_left]
    exact hp.trans (le_mul_of_one_le_right (hp₁.le.trans hp) hs')
  have hp : p₁ ∈ Set.Icc (f 1) (f t) := ⟨by rw [hf₁]; exact hp₁.le, hf₂⟩
  obtain ⟨g, hg, he⟩ := intermediate_value_Icc (f := f) ht.le
    ((continuousOn_ratioPower ρ).mono fun _ hx => hx.1) hp
  change f g = p₁ at he
  have hg' : 1 < g := hg.1.lt_of_ne (by
    intro h
    rw [← h, hf₁] at he
    linarith)
  let b := ratioB ρ g
  have hb : 1 < b := by
    have e : ratioB ρ 1 = 1 := by norm_num [ratioB, secondFactor]
    rw [← e]
    exact ratioB_strictMonoOn hρ (Set.mem_Ici.mpr (le_refl (1 : ℝ))) hg.1 hg'
  have hr : power₂ b g = p₂ := by
    have h := power_ratio hb hg'
    change power₁ b g = p₁ at he
    rw [he] at h
    have e : secondFactor g / (b^2-1) = ρ := by
      dsimp [b]
      rw [ratioB_square hρ hg.1, add_sub_cancel_left]
      field_simp [(secondFactor_pos hg').ne']
    rw [e] at h
    exact (div_left_inj₀ hp₁.ne').1 h
  refine ⟨(b,g), ⟨hb, hg', he, hr⟩, ?_⟩
  rintro ⟨b',g'⟩ ⟨hb',hg',hp',hq'⟩
  have hbg' : b' = ratioB ρ g' := by
    have h := power_ratio hb' hg'
    rw [hp', hq'] at h
    have hh : ρ*(b'^2-1) = secondFactor g' :=
      ((div_eq_iff (sq_sub_one_pos hb').ne').1 h.symm).symm
    have hbs := ratioB_square hρ hg'.le
    have heq : b'^2 = ratioB ρ g'^2 := by
      have e := (eq_div_iff hρ.ne').2 (by linarith only [hh] : (b'^2-1)*ρ = secondFactor g')
      linarith only [e, hbs]
    exact (sq_eq_sq₀ (by positivity : 0 ≤ b') (by exact Real.sqrt_nonneg _)).1 heq
  have he' : f g' = p₁ := by change power₁ (ratioB ρ g') g' = p₁; rw [← hbg', hp']
  have eg : g' = g := (ratioPower_strictMonoOn hρ).injOn hg'.le hg.1 (he'.trans he.symm)
  exact Prod.ext (hbg'.trans (congrArg (ratioB ρ) eg)) eg

/-- The power map is a bijection on the open positive quadrants specified in the source. -/
theorem power_map_bijective :
    Set.BijOn (fun bg : ℝ × ℝ => (power₁ bg.1 bg.2, power₂ bg.1 bg.2))
      {bg | 1 < bg.1 ∧ 1 < bg.2} {p | 0 < p.1 ∧ 0 < p.2} := by
  refine ⟨?_, ?_, ?_⟩
  · intro bg h
    exact ⟨power₁_pos h.1 h.2.le, power₂_pos h.1.le h.2⟩
  · intro a ha b hb h
    obtain ⟨bg, _, uniq⟩ := existsUnique_powers (power₁_pos ha.1 ha.2.le)
      (power₂_pos ha.1.le ha.2)
    exact (uniq a ⟨ha.1, ha.2, rfl, rfl⟩).trans
      (uniq b ⟨hb.1, hb.2, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩).symm
  · intro p hp
    obtain ⟨bg, ⟨h1,h2,h3,h4⟩, _⟩ := existsUnique_powers hp.1 hp.2
    exact ⟨bg, ⟨h1,h2⟩, Prod.ext h3 h4⟩

theorem equal_power_curve (hB : 1 < B) (hG : 1 < G)
    (h : power₁ B G = power₂ B G) : B^2-G = (G-1)^3/(4*G) := by
  have hr := power_ratio hB hG
  rw [← h, div_self (power₁_pos hB hG.le).ne'] at hr
  have he := (eq_div_iff (sq_sub_one_pos hB).ne').1 hr
  unfold secondFactor at he
  have hG₀ : G ≠ 0 := by positivity
  field_simp at he ⊢
  linear_combination he

end

end InfoTheory.PaperProofs.GaussianMacFeedbackCorner
