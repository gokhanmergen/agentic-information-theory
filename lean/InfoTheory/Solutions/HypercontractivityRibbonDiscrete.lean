import InfoTheory.Solutions.HypercontractivityRibbonDiscreteOneCoordinate
import InfoTheory.Problems.HypercontractivityRibbonDiscrete
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Formal Proof of Two-Valued Extremality for the QSC Hypercontractivity Ribbon

We prove `InfoTheory.Problems.HypercontractivityRibbonDiscrete.Statement`:
for every alphabet size `m ≥ 3`, crossover probability `α ∈ [0, 1]`, and exponents `1 < p ≤ q`,
passing the two-valued functional hypercontractivity test (`passesTwoValuedHCTest`) implies
membership in Nair's forward hypercontractivity ribbon (`inFullHypercontractivityRibbon`) for
the uniform-input `m`-ary symmetric channel `QSC(m, α)`.

## Proof Overview
1. **Two-valued reduction & KL implication (Proposition 1):**
   The QSC Markov operator `(T_λ f)(y) = λ f(y) + (1 - λ) f̄` (with `λ = 1 - m α / (m - 1)`)
   is self-adjoint and preserves nonnegativity and two-valuedness, so `passesTwoValuedHCTest`
   is equivalent to both primal (`‖T_λ f‖_q ≤ ‖f‖_p`) and dual (`‖T_λ g‖_{p'} ≤ ‖g‖_{q'}`)
   two-valued operator bounds. Conversely, `‖T_λ f‖_q ≤ ‖f‖_p` for all `f ≥ 0` implies
   `inFullHypercontractivityRibbon` via `Real.log_le_sub_one_of_pos`.
2. **Boundary cases:** `p = q` (Jensen), `λ = 0` (constant output), `λ = 1` (contradiction on
   `e_0` when `p < q`).
3. **Positivity, Euler–Lagrange, and root counting (Theorem 2):**
   Every global maximizer `f*` of `‖T_λ f‖_q / ‖f‖_p` on the compact simplex `S = {f ≥ 0 : f̄ = 1}`
   satisfies `f*_i > 0` and `(T_λ f*)_i > 0` (Lemma 1). Stationarity forces all coordinates to
   solve `h(x) = c₂`; Rolle's theorem and MVT on `ψ(x) = (q-2) ln(λ x + 1 - λ) - (p-2) ln x`
   cap the root count at two for `λ ∈ (0, 1)` (all `1 < p < q`) and `λ < 0` with `2 ≤ p < q`,
   while Hölder duality handles `λ < 0` with `1 < p < q ≤ 2`.
4. **Universal self-dual hypercontractivity (Theorem 4):**
   For `λ = -μ ∈ [-1/(m-1), 0)`, weighted AM–GM proves `‖T_{-μ} f‖_{1+1/μ} ≤ ‖f‖_{1+μ}` for
   all `f ≥ 0`, unconditionally certifying the rectangle `p ≥ 1 + μ, q ≤ 1 + 1/μ`.
5. **Negative-correlation corners (`λ = -μ < 0`, `1 < p < 2 < q`):**
   For `1 < p < 1 + μ, q > 2`, finite-dimensional Carathéodory reduction embeds the simplex `S`
   into a compact 7-dimensional space `K_m` of 3-point mixtures below the top atom `b ∈ [1, m]`.
   An explicit `sSup` supporting line, MVT zero-counting, and boundary perturbation `b ↦ b - ε`
   collapse any global maximizer with `M* > 1` to a two-point distribution with weight `w* ≤ (m-1)/m`,
   which is ruled out by `[0, 1]`-concavity of the linearized functional `Ψ_c`. Hölder duality
   maps the upper corner `1 + μ ≤ p < 2, q > 1 + 1/μ` directly into the lower corner.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.HypercontractivityRibbonDiscrete

namespace InfoTheory.Solutions.HypercontractivityRibbonDiscrete

noncomputable section

/-! ### Section 1: Elementary Real-Analysis, Power, Hölder, and Jensen Helpers -/

private lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

/-- Hölder conjugate `r' = r / (r - 1)` for `r > 1`. -/
private def conjExp (r : ℝ) : ℝ := r / (r - 1)

private lemma conjExp_gt_one {r : ℝ} (hr : 1 < r) : 1 < conjExp r := by
  unfold conjExp
  rw [one_lt_div (by linarith)]
  linarith

private lemma conjExp_inv_add {r : ℝ} (hr : 1 < r) :
    1 / r + 1 / conjExp r = 1 := by
  unfold conjExp
  have hr0 : r ≠ 0 := by linarith
  have hr1 : r - 1 ≠ 0 := by linarith
  field_simp [hr0, hr1]
  ring

private lemma conjExp_sub_one_mul {r : ℝ} (hr : 1 < r) :
    (r - 1) * conjExp r = r := by
  unfold conjExp
  have hr1 : r - 1 ≠ 0 := by linarith
  field_simp [hr1]

private lemma conjExp_conjExp {r : ℝ} (hr : 1 < r) :
    conjExp (conjExp r) = r := by
  unfold conjExp
  have hr1 : r - 1 ≠ 0 := by linarith
  have hr0 : r ≠ 0 := by linarith
  have hden : r / (r - 1) - 1 = 1 / (r - 1) := by field_simp [hr1]; ring
  rw [hden]
  field_simp [hr1]

private lemma conjExp_le_conjExp {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    conjExp q ≤ conjExp p := by
  unfold conjExp
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  rw [div_le_div_iff₀ hq1 hp1]
  nlinarith

private lemma conjExp_lt_conjExp {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    conjExp q < conjExp p := by
  unfold conjExp
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  rw [div_lt_div_iff₀ hq1 hp1]
  nlinarith

/-- Tangent-line lower bound for convex power `s ↦ s ^ α` (`α ≥ 1`) at `c > 0`:
    `c ^ α + α * c ^ (α - 1) * (s - c) ≤ s ^ α` for all `s ≥ 0`. -/
private lemma rpow_tangent_le {α c s : ℝ} (hα : 1 ≤ α) (hc : 0 < c) (hs : 0 ≤ s) :
    c ^ α + α * c ^ (α - 1) * (s - c) ≤ s ^ α := by
  rcases eq_or_lt_of_le hα with rfl | hα1
  · simp [Real.rpow_one, Real.rpow_zero]
  · have hinv1 : 0 < 1 / α := by positivity
    have hinv2 : 0 < 1 - 1 / α := by
      have : 1 / α < 1 := (div_lt_one (by linarith)).mpr hα1
      linarith
    have hsum : 1 / α + (1 - 1 / α) = 1 := by ring
    have ham := Real.geom_mean_le_arith_mean2_weighted
      (le_of_lt hinv1) (le_of_lt hinv2) (Real.rpow_nonneg hs α)
      (Real.rpow_nonneg (le_of_lt hc) α) hsum
    have h1 : (s ^ α) ^ (1 / α) = s := by
      rw [← Real.rpow_mul hs, mul_one_div_cancel (by linarith), Real.rpow_one]
    have h2 : (c ^ α) ^ (1 - 1 / α) = c ^ (α - 1) := by
      rw [← Real.rpow_mul (le_of_lt hc)]
      congr 1
      have hα0 : α ≠ 0 := by linarith
      field_simp [hα0]
    rw [h1, h2] at ham
    have hmul := mul_le_mul_of_nonneg_left ham (show (0 : ℝ) ≤ α by linarith)
    have hα0 : α ≠ 0 := by linarith
    have hlhs : α * (s * c ^ (α - 1)) = α * c ^ (α - 1) * s := by ring
    have hrhs : α * (1 / α * s ^ α + (1 - 1 / α) * c ^ α) = s ^ α + (α - 1) * c ^ α := by
      field_simp [hα0]
    have hc_pow : c ^ (α - 1) * c = c ^ α := by
      rw [← Real.rpow_add_one (ne_of_gt hc)]
      congr 1; ring
    have hexpand : c ^ α + α * c ^ (α - 1) * (s - c) = α * c ^ (α - 1) * s - (α - 1) * c ^ α := by
      calc c ^ α + α * c ^ (α - 1) * (s - c)
          = c ^ α + α * c ^ (α - 1) * s - α * (c ^ (α - 1) * c) := by ring
        _ = c ^ α + α * c ^ (α - 1) * s - α * c ^ α := by rw [hc_pow]
        _ = α * c ^ (α - 1) * s - (α - 1) * c ^ α := by ring
    linarith

/-- Uniform average of a function on `Fin m`. -/
private def avg {m : ℕ} (f : Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, f i

/-- Uniform `r`-th power mean `(1/m) ∑ (f i)^r`. -/
private def meanPow {m : ℕ} (r : ℝ) (f : Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, (f i) ^ r

/-- Uniform `L^r` norm `((1/m) ∑ (f i)^r)^(1/r)` for nonnegative functions. -/
private def normR {m : ℕ} (r : ℝ) (f : Fin m → ℝ) : ℝ :=
  (meanPow r f) ^ (1 / r)

private lemma avg_nonneg {m : ℕ} {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hf i)

private lemma meanPow_nonneg {m : ℕ} {r : ℝ} {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ meanPow r f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) r)

private lemma normR_nonneg {m : ℕ} {r : ℝ} {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ normR r f :=
  Real.rpow_nonneg (meanPow_nonneg hf) _

private lemma normR_rpow {m : ℕ} {r : ℝ} (hr : 0 < r) {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (normR r f) ^ r = meanPow r f := by
  unfold normR
  rw [← Real.rpow_mul (meanPow_nonneg hf), one_div_mul_cancel (ne_of_gt hr), Real.rpow_one]

private lemma normR_eq_zero_iff {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 < r)
    {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) :
    normR r f = 0 ↔ ∀ i, f i = 0 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  constructor
  · intro h i
    have hmp : meanPow r f = 0 := by
      rw [← normR_rpow hr hf, h, Real.zero_rpow (ne_of_gt hr)]
    unfold meanPow at hmp
    have hsum : ∑ j : Fin m, (f j) ^ r = 0 := by
      have := mul_eq_zero.mp hmp
      rcases this with h1 | h2
      · exfalso; exact ne_of_gt (by positivity : (0 : ℝ) < 1 / (m : ℝ)) h1
      · exact h2
    have hterm : (f i) ^ r = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Real.rpow_nonneg (hf j) r)).mp hsum
        i (Finset.mem_univ i)
    rcases (hf i).eq_or_lt with h0 | hpos
    · exact h0.symm
    · exfalso; exact ne_of_gt (Real.rpow_pos_of_pos hpos r) hterm
  · intro h
    unfold normR meanPow
    simp only [h, Real.zero_rpow (ne_of_gt hr), Finset.sum_const_zero, mul_zero,
      Real.zero_rpow (ne_of_gt (one_div_pos.mpr hr))]

private lemma avg_const {m : ℕ} (hm : 0 < m) (c : ℝ) : avg (fun _ : Fin m => c) = c := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm0]

private lemma meanPow_const {m : ℕ} (hm : 0 < m) (r c : ℝ) :
    meanPow r (fun _ : Fin m => c) = c ^ r := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  unfold meanPow
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm0]

private lemma normR_const {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 < r) {c : ℝ} (hc : 0 ≤ c) :
    normR r (fun _ : Fin m => c) = c := by
  unfold normR
  rw [meanPow_const hm, ← Real.rpow_mul hc, mul_one_div_cancel (ne_of_gt hr), Real.rpow_one]

private lemma normR_smul {m : ℕ} {r : ℝ} (hr : 0 < r) {c : ℝ} (hc : 0 ≤ c)
    {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) :
    normR r (fun i => c * f i) = c * normR r f := by
  have hmp : meanPow r (fun i => c * f i) = c ^ r * meanPow r f := by
    unfold meanPow
    have hsum : ∑ i : Fin m, (c * f i) ^ r = c ^ r * ∑ i : Fin m, (f i) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Real.mul_rpow hc (hf i)
    rw [hsum]; ring
  unfold normR
  rw [hmp, Real.mul_rpow (Real.rpow_nonneg hc r) (meanPow_nonneg hf),
    ← Real.rpow_mul hc, mul_one_div_cancel (ne_of_gt hr), Real.rpow_one]

/-- Jensen's inequality for `x ↦ x ^ r` (`r ≥ 1`) on uniform averages over `Fin m`. -/
private lemma avg_rpow_le_meanPow {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 1 ≤ r)
    {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (avg f) ^ r ≤ meanPow r f := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ r) := convexOn_rpow hr
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ 1 / (m : ℝ) := fun _ _ => by positivity
  have hw1 : ∑ _i ∈ (Finset.univ : Finset (Fin m)), (1 : ℝ) / (m : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hm0]
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin m)), f i ∈ Set.Ici (0 : ℝ) := fun i _ => hf i
  have hj := hconv.map_sum_le hw0 hw1 hmem
  simpa only [avg, meanPow, smul_eq_mul, Finset.mul_sum] using hj

private lemma avg_le_normR {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 1 ≤ r)
    {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) :
    avg f ≤ normR r f := by
  have hrpos : 0 < r := by linarith
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (avg_nonneg hf) r)
    (avg_rpow_le_meanPow hm hr hf) (le_of_lt (one_div_pos.mpr hrpos))
  rw [← Real.rpow_mul (avg_nonneg hf), mul_one_div_cancel (ne_of_gt hrpos), Real.rpow_one] at h
  exact h

/-- Monotonicity of uniform `L^r` norms: `‖f‖_{r₁} ≤ ‖f‖_{r₂}` for `0 < r₁ ≤ r₂`. -/
private lemma normR_mono {m : ℕ} (hm : 0 < m) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) :
    normR r₁ f ≤ normR r₂ f := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hle
  have hratio : 1 ≤ r₂ / r₁ := (one_le_div hr₁).mpr hle
  have hj := avg_rpow_le_meanPow hm hratio (f := fun i => (f i) ^ r₁)
    (fun i => Real.rpow_nonneg (hf i) r₁)
  have hlhs : avg (fun i => (f i) ^ r₁) = meanPow r₁ f := rfl
  have hrhs : meanPow (r₂ / r₁) (fun i => (f i) ^ r₁) = meanPow r₂ f := by
    unfold meanPow
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.rpow_mul (hf i), mul_div_cancel₀ _ (ne_of_gt hr₁)]
  rw [hlhs, hrhs] at hj
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (meanPow_nonneg hf) _) hj
    (le_of_lt (one_div_pos.mpr hr₂))
  rw [← Real.rpow_mul (meanPow_nonneg hf)] at hpow
  have hexp : r₂ / r₁ * (1 / r₂) = 1 / r₁ := by
    field_simp [ne_of_gt hr₁, ne_of_gt hr₂]
  rw [hexp] at hpow
  exact hpow

/-- Discrete Hölder's inequality for uniform averages on `Fin m`. -/
private lemma holder_avg {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 1 < r)
    {f g : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    avg (fun i => f i * g i) ≤ normR r f * normR (conjExp r) g := by
  have hr' : 1 < conjExp r := conjExp_gt_one hr
  have hr0 : 0 < r := by linarith
  have hr'0 : 0 < conjExp r := by linarith
  by_cases hfn : normR r f = 0
  · have hfz : ∀ i, f i = 0 := (normR_eq_zero_iff hm hr0 hf).mp hfn
    simp [avg, hfz, hfn]
  by_cases hgn : normR (conjExp r) g = 0
  · have hgz : ∀ i, g i = 0 := (normR_eq_zero_iff hm hr'0 hg).mp hgn
    simp [avg, hgz, hgn]
  have hfpos : 0 < normR r f := lt_of_le_of_ne (normR_nonneg hf) (Ne.symm hfn)
  have hgpos : 0 < normR (conjExp r) g := lt_of_le_of_ne (normR_nonneg hg) (Ne.symm hgn)
  set A := normR r f
  set B := normR (conjExp r) g
  have hterm : ∀ i : Fin m,
      (f i / A) * (g i / B) ≤ (1 / r) * (f i / A) ^ r + (1 / conjExp r) * (g i / B) ^ (conjExp r) := by
    intro i
    have hfi : 0 ≤ f i / A := div_nonneg (hf i) (le_of_lt hfpos)
    have hgi : 0 ≤ g i / B := div_nonneg (hg i) (le_of_lt hgpos)
    have ham := Real.geom_mean_le_arith_mean2_weighted
      (le_of_lt (one_div_pos.mpr hr0)) (le_of_lt (one_div_pos.mpr hr'0))
      (Real.rpow_nonneg hfi r) (Real.rpow_nonneg hgi (conjExp r)) (conjExp_inv_add hr)
    rw [← Real.rpow_mul hfi, mul_one_div_cancel (ne_of_gt hr0), Real.rpow_one,
      ← Real.rpow_mul hgi, mul_one_div_cancel (ne_of_gt hr'0), Real.rpow_one] at ham
    exact ham
  have hsum : avg (fun i => (f i / A) * (g i / B)) ≤
      (1 / r) * meanPow r (fun i => f i / A) +
      (1 / conjExp r) * meanPow (conjExp r) (fun i => g i / B) := by
    unfold avg meanPow
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
    linarith
  have hnormA : meanPow r (fun i => f i / A) = 1 := by
    have hdiv : meanPow r (fun i => f i / A) = meanPow r f / A ^ r := by
      unfold meanPow
      have hsum : ∑ i : Fin m, (f i / A) ^ r = (∑ i : Fin m, (f i) ^ r) / A ^ r := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => Real.div_rpow (hf i) (le_of_lt hfpos) r
      rw [hsum]; ring
    rw [hdiv, normR_rpow hr0 hf]
    exact div_self (ne_of_gt (by rw [← normR_rpow hr0 hf]; exact Real.rpow_pos_of_pos hfpos r))
  have hnormB : meanPow (conjExp r) (fun i => g i / B) = 1 := by
    have hdiv : meanPow (conjExp r) (fun i => g i / B) = meanPow (conjExp r) g / B ^ (conjExp r) := by
      unfold meanPow
      have hsum : ∑ i : Fin m, (g i / B) ^ conjExp r = (∑ i : Fin m, (g i) ^ conjExp r) / B ^ conjExp r := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => Real.div_rpow (hg i) (le_of_lt hgpos) (conjExp r)
      rw [hsum]; ring
    rw [hdiv, normR_rpow hr'0 hg]
    exact div_self (ne_of_gt (by rw [← normR_rpow hr'0 hg]; exact Real.rpow_pos_of_pos hgpos _))
  rw [hnormA, hnormB, mul_one, mul_one, conjExp_inv_add hr] at hsum
  have hlhs : avg (fun i => (f i / A) * (g i / B)) = avg (fun i => f i * g i) / (A * B) := by
    unfold avg
    have hsum' : ∑ i : Fin m, (f i / A) * (g i / B) = (∑ i : Fin m, f i * g i) / (A * B) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum']; ring
  rw [hlhs, div_le_one (mul_pos hfpos hgpos)] at hsum
  exact hsum

/-! ### Section 2: QSC Markov Operator `Tlam` and Proposition 1 -/

/-- Self-adjoint QSC Markov operator `(T_λ f)(y) = λ f(y) + (1 - λ) f̄`. -/
private def Tlam {m : ℕ} (lam : ℝ) (f : Fin m → ℝ) (y : Fin m) : ℝ :=
  lam * f y + (1 - lam) * avg f

private lemma qsc_trans_eq_lam {m : ℕ} (hm : 2 ≤ m) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (x y : Fin m) :
    let lam := 1 - (m : ℝ) / ((m : ℝ) - 1) * α
    (qarySC m hm α h0 h1).trans x y = (if y = x then lam else 0) + (1 - lam) / (m : ℝ) := by
  intro lam
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  simp only [qarySC]
  split_ifs
  · dsimp only [lam]; field_simp [hm0, hm1]; ring
  · dsimp only [lam]; field_simp [hm0, hm1]; ring

private lemma Tlam_eq_sum_trans {m : ℕ} (hm : 2 ≤ m) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (f : Fin m → ℝ) (y : Fin m) :
    let lam := 1 - (m : ℝ) / ((m : ℝ) - 1) * α
    Tlam lam f y = ∑ x : Fin m, (qarySC m hm α h0 h1).trans x y * f x := by
  intro lam
  have hterm : ∀ x : Fin m, (qarySC m hm α h0 h1).trans x y * f x =
      (if y = x then lam * f x else 0) + ((1 - lam) / (m : ℝ)) * f x := by
    intro x
    rw [qsc_trans_eq_lam hm α h0 h1 x y]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1s : ∑ x : Fin m, (if y = x then lam * f x else 0) = lam * f y := by
    simp
  have h2s : ∑ x : Fin m, (1 - lam) / (m : ℝ) * f x = (1 - lam) * avg f := by
    rw [← Finset.mul_sum]
    unfold avg; ring
  rw [h1s, h2s]; rfl

private lemma Tlam_nonneg {m : ℕ} (hm : 2 ≤ m) {lam : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1)
    {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) (y : Fin m) :
    0 ≤ Tlam lam f y := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  unfold Tlam avg
  have hsplit : ∑ i : Fin m, f i = f y + ∑ i ∈ Finset.univ.erase y, f i :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ y)).symm
  rw [hsplit]
  have hcoeff : 0 ≤ lam + (1 - lam) / (m : ℝ) := by
    have : -1 ≤ lam * ((m : ℝ) - 1) := by
      have := mul_le_mul_of_nonneg_right hlo (le_of_lt hm1)
      rwa [neg_mul, one_div_mul_cancel (ne_of_gt hm1)] at this
    rw [show lam + (1 - lam) / (m : ℝ) = (lam * ((m : ℝ) - 1) + 1) / (m : ℝ) by
      field_simp [ne_of_gt hm0]; ring]
    exact div_nonneg (by linarith) (le_of_lt hm0)
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase y, f i :=
    Finset.sum_nonneg fun i _ => hf i
  have h1m : 0 ≤ (1 - lam) / (m : ℝ) := div_nonneg (by linarith) (le_of_lt hm0)
  have hrew : lam * f y + (1 - lam) * (1 / (m : ℝ) * (f y + ∑ i ∈ Finset.univ.erase y, f i)) =
      (lam + (1 - lam) / (m : ℝ)) * f y + ((1 - lam) / (m : ℝ)) * ∑ i ∈ Finset.univ.erase y, f i := by
    ring
  rw [hrew]
  exact add_nonneg (mul_nonneg hcoeff (hf y)) (mul_nonneg h1m hrest)

private lemma Tlam_avg {m : ℕ} (hm : 0 < m) (lam : ℝ) (f : Fin m → ℝ) :
    avg (Tlam lam f) = avg f := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  unfold avg Tlam
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change 1 / (m : ℝ) * (lam * ∑ x : Fin m, f x + (m : ℝ) * ((1 - lam) * (1 / (m : ℝ) * ∑ i : Fin m, f i))) =
    1 / (m : ℝ) * ∑ i : Fin m, f i
  field_simp [hm0]
  ring

private lemma Tlam_self_adjoint {m : ℕ} (lam : ℝ) (f g : Fin m → ℝ) :
    avg (fun y => Tlam lam f y * g y) = avg (fun x => f x * Tlam lam g x) := by
  unfold avg Tlam
  have hlhs : ∑ y : Fin m, (lam * f y + (1 - lam) * avg f) * g y =
      lam * (∑ y : Fin m, f y * g y) +
      (1 - lam) * (1 / (m : ℝ)) * (∑ i : Fin m, f i) * (∑ y : Fin m, g y) := by
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    unfold avg; ring
  have hrhs : ∑ x : Fin m, f x * (lam * g x + (1 - lam) * avg g) =
      lam * (∑ x : Fin m, f x * g x) +
      (1 - lam) * (1 / (m : ℝ)) * (∑ x : Fin m, f x) * (∑ i : Fin m, g i) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 : ∑ x : Fin m, f x * (lam * g x) = lam * ∑ x : Fin m, f x * g x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∑ x : Fin m, f x * ((1 - lam) * avg g) =
        (1 - lam) * (1 / (m : ℝ)) * (∑ x : Fin m, f x) * (∑ i : Fin m, g i) := by
      rw [← Finset.sum_mul]; unfold avg; ring
    rw [h1, h2]
  dsimp only
  rw [hlhs, hrhs]

private lemma Tlam_twoValued {m : ℕ} (lam : ℝ) {f : Fin m → ℝ} (hf : IsTwoValued f) :
    IsTwoValued (Tlam lam f) := by
  obtain ⟨a, b, hab⟩ := hf
  refine ⟨lam * a + (1 - lam) * avg f, lam * b + (1 - lam) * avg f, fun x => ?_⟩
  rcases hab x with h | h
  · left; simp [Tlam, h]
  · right; simp [Tlam, h]

private lemma rpow_twoValued {α : Type*} (r : ℝ) {f : α → ℝ} (hf : IsTwoValued f) :
    IsTwoValued (fun x => (f x) ^ r) := by
  obtain ⟨a, b, hab⟩ := hf
  refine ⟨a ^ r, b ^ r, fun x => ?_⟩
  rcases hab x with h | h
  · left; simp [h]
  · right; simp [h]

private lemma qsc_joint_marginals {m : ℕ} (hm : 2 ≤ m) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    let P := (qarySC m hm α h0 h1).joint ProbDist.uniform
    (∀ x, P.fst.pmf x = 1 / (m : ℝ)) ∧ (∀ y, P.snd.pmf y = 1 / (m : ℝ)) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  intro P
  constructor
  · intro x
    simp only [P, ProbDist.fst, DMC.joint, ProbDist.uniform, Fintype.card_fin]
    rw [← Finset.mul_sum, (qarySC m hm α h0 h1).sum_one, mul_one]
  · intro y
    simp only [P, ProbDist.snd, DMC.joint, ProbDist.uniform, Fintype.card_fin]
    rw [← Finset.mul_sum]
    have hsymm : ∀ x : Fin m, (qarySC m hm α h0 h1).trans x y = (qarySC m hm α h0 h1).trans y x := by
      intro x; simp only [qarySC]; by_cases h : y = x <;> simp [h, eq_comm]
    simp_rw [hsymm, (qarySC m hm α h0 h1).sum_one, mul_one]

private lemma qsc_joint_bilinear {m : ℕ} (hm : 2 ≤ m) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (f g : Fin m → ℝ) :
    haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    let P := (qarySC m hm α h0 h1).joint ProbDist.uniform
    let lam := 1 - (m : ℝ) / ((m : ℝ) - 1) * α
    ∑ xy : Fin m × Fin m, P.pmf xy * f xy.1 * g xy.2 = avg (fun y => Tlam lam f y * g y) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  intro P lam
  rw [Fintype.sum_prod_type_right]
  unfold avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Tlam_eq_sum_trans hm α h0 h1 f y]
  simp only [P, DMC.joint, ProbDist.uniform, Fintype.card_fin]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Proposition 1(a), primal direction:
    `passesTwoValuedHCTest P p q` implies `‖T_λ f‖_q ≤ ‖f‖_p` for all two-valued `f ≥ 0`. -/
private lemma twoValued_primal_of_test {m : ℕ} (hm : 2 ≤ m) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    let P := (qarySC m hm α h0 h1).joint ProbDist.uniform
    let lam := 1 - (m : ℝ) / ((m : ℝ) - 1) * α
    passesTwoValuedHCTest P p q →
    ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → IsTwoValued f → normR q (Tlam lam f) ≤ normR p f := by
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  intro P lam htest f hf h2v
  have hm0 : 0 < m := by omega
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  have hq0 : 0 < q := by linarith
  have hq' : 1 < conjExp q := conjExp_gt_one hq
  have hlam_lo : -(1 / ((m : ℝ) - 1)) ≤ lam := by
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
    dsimp only [lam]
    have hle : (m : ℝ) / ((m : ℝ) - 1) * α ≤ (m : ℝ) / ((m : ℝ) - 1) * 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hident : 1 - (m : ℝ) / ((m : ℝ) - 1) * 1 = -(1 / ((m : ℝ) - 1)) := by
      field_simp [ne_of_gt hm1]; ring
    linarith
  have hlam_hi : lam ≤ 1 := by
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
    dsimp only [lam]
    have : 0 ≤ (m : ℝ) / ((m : ℝ) - 1) * α := by positivity
    linarith
  have hTf_nn : ∀ y, 0 ≤ Tlam lam f y := Tlam_nonneg hm hlam_lo hlam_hi hf
  let g : Fin m → ℝ := fun y => (Tlam lam f y) ^ (q - 1)
  have hg_nn : ∀ y, 0 ≤ g y := fun y => Real.rpow_nonneg (hTf_nn y) _
  have hg_2v : IsTwoValued g := rpow_twoValued (q - 1) (Tlam_twoValued lam h2v)
  have hspec := htest f g hf hg_nn h2v hg_2v
  obtain ⟨hfst, hsnd⟩ := qsc_joint_marginals hm α h0 h1
  rw [qsc_joint_bilinear hm α h0 h1 f g] at hspec
  have hrhs1 : (∑ x : Fin m, P.fst.pmf x * (f x) ^ p) ^ (1 / p) = normR p f := by
    have h1 : ∑ x : Fin m, P.fst.pmf x * (f x) ^ p = (1 / (m : ℝ)) * ∑ x : Fin m, (f x) ^ p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [hfst x]
    rw [h1]; rfl
  have hrhs2 : (∑ y : Fin m, P.snd.pmf y * (g y) ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) =
      normR (conjExp q) g := by
    have h1 : ∑ y : Fin m, P.snd.pmf y * (g y) ^ (q / (q - 1)) =
        (1 / (m : ℝ)) * ∑ y : Fin m, (g y) ^ (conjExp q) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by rw [hsnd y]; rfl
    rw [h1]; rfl
  rw [hrhs1, hrhs2] at hspec
  have hlhs : avg (fun y => Tlam lam f y * g y) = (normR q (Tlam lam f)) ^ q := by
    rw [normR_rpow hq0 hTf_nn]
    unfold avg meanPow
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [g]
    rcases (hTf_nn y).eq_or_lt with h0y | hposy
    · rw [← h0y, zero_mul, Real.zero_rpow (ne_of_gt hq0)]
    · rw [← Real.rpow_one_add' (le_of_lt hposy) (by linarith : 1 + (q - 1) ≠ 0)]
      ring_nf
  have hgnorm : normR (conjExp q) g = (normR q (Tlam lam f)) ^ (q - 1) := by
    have hmp : meanPow (conjExp q) g = meanPow q (Tlam lam f) := by
      unfold meanPow
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [g]
      rw [← Real.rpow_mul (hTf_nn y), conjExp_sub_one_mul hq]
    unfold normR
    rw [hmp, ← Real.rpow_mul (meanPow_nonneg hTf_nn)]
    congr 1
    unfold conjExp
    field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]
  rw [hlhs, hgnorm] at hspec
  rcases (normR_nonneg hTf_nn (r := q)).eq_or_lt with h0n | hposn
  · rw [← h0n]; exact normR_nonneg hf
  · have hpow_split : (normR q (Tlam lam f)) ^ q =
        normR q (Tlam lam f) * (normR q (Tlam lam f)) ^ (q - 1) := by
      rw [← Real.rpow_one_add' (le_of_lt hposn) (by linarith : 1 + (q - 1) ≠ 0)]
      ring_nf
    rw [hpow_split] at hspec
    exact le_of_mul_le_mul_right hspec (Real.rpow_pos_of_pos hposn _)

/-- Proposition 1(a), dual direction:
    `passesTwoValuedHCTest P p q` implies `‖T_λ g‖_{p'} ≤ ‖g‖_{q'}` for all two-valued `g ≥ 0`. -/
private lemma twoValued_dual_of_test {m : ℕ} (hm : 2 ≤ m) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    let P := (qarySC m hm α h0 h1).joint ProbDist.uniform
    let lam := 1 - (m : ℝ) / ((m : ℝ) - 1) * α
    passesTwoValuedHCTest P p q →
    ∀ g : Fin m → ℝ, (∀ i, 0 ≤ g i) → IsTwoValued g →
      normR (conjExp p) (Tlam lam g) ≤ normR (conjExp q) g := by
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  intro P lam htest g hg h2v
  have hp' : 1 < conjExp p := conjExp_gt_one hp
  have hp'0 : 0 < conjExp p := by linarith
  have hlam_lo : -(1 / ((m : ℝ) - 1)) ≤ lam := by
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
    dsimp only [lam]
    have hle : (m : ℝ) / ((m : ℝ) - 1) * α ≤ (m : ℝ) / ((m : ℝ) - 1) * 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hident : 1 - (m : ℝ) / ((m : ℝ) - 1) * 1 = -(1 / ((m : ℝ) - 1)) := by
      field_simp [ne_of_gt hm1]; ring
    linarith
  have hlam_hi : lam ≤ 1 := by
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
    dsimp only [lam]
    have : 0 ≤ (m : ℝ) / ((m : ℝ) - 1) * α := by positivity
    linarith
  have hTg_nn : ∀ x, 0 ≤ Tlam lam g x := Tlam_nonneg hm hlam_lo hlam_hi hg
  let f : Fin m → ℝ := fun x => (Tlam lam g x) ^ (conjExp p - 1)
  have hf_nn : ∀ x, 0 ≤ f x := fun x => Real.rpow_nonneg (hTg_nn x) _
  have hf_2v : IsTwoValued f := rpow_twoValued (conjExp p - 1) (Tlam_twoValued lam h2v)
  have hspec := htest f g hf_nn hg hf_2v h2v
  obtain ⟨hfst, hsnd⟩ := qsc_joint_marginals hm α h0 h1
  rw [qsc_joint_bilinear hm α h0 h1 f g, Tlam_self_adjoint lam f g] at hspec
  have hrhs1 : (∑ x : Fin m, P.fst.pmf x * (f x) ^ p) ^ (1 / p) = normR p f := by
    have h1 : ∑ x : Fin m, P.fst.pmf x * (f x) ^ p = (1 / (m : ℝ)) * ∑ x : Fin m, (f x) ^ p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [hfst x]
    rw [h1]; rfl
  have hrhs2 : (∑ y : Fin m, P.snd.pmf y * (g y) ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) =
      normR (conjExp q) g := by
    have h1 : ∑ y : Fin m, P.snd.pmf y * (g y) ^ (q / (q - 1)) =
        (1 / (m : ℝ)) * ∑ y : Fin m, (g y) ^ (conjExp q) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by rw [hsnd y]; rfl
    rw [h1]; rfl
  rw [hrhs1, hrhs2] at hspec
  have hlhs : avg (fun x => f x * Tlam lam g x) = (normR (conjExp p) (Tlam lam g)) ^ (conjExp p) := by
    rw [normR_rpow hp'0 hTg_nn]
    unfold avg meanPow
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [f]
    rcases (hTg_nn x).eq_or_lt with h0x | hposx
    · rw [← h0x, mul_zero, Real.zero_rpow (ne_of_gt hp'0)]
    · rw [mul_comm, ← Real.rpow_one_add' (le_of_lt hposx) (by linarith : 1 + (conjExp p - 1) ≠ 0)]
      ring_nf
  have hfnorm : normR p f = (normR (conjExp p) (Tlam lam g)) ^ (conjExp p - 1) := by
    have hmul_exp : (conjExp p - 1) * p = conjExp p := by
      have := conjExp_sub_one_mul hp'
      rwa [conjExp_conjExp hp] at this
    have hmp : meanPow p f = meanPow (conjExp p) (Tlam lam g) := by
      unfold meanPow
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [f]
      rw [← Real.rpow_mul (hTg_nn x), hmul_exp]
    unfold normR
    rw [hmp, ← Real.rpow_mul (meanPow_nonneg hTg_nn)]
    congr 1
    unfold conjExp
    field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]
    ring
  rw [hlhs, hfnorm] at hspec
  rcases (normR_nonneg hTg_nn (r := conjExp p)).eq_or_lt with h0n | hposn
  · rw [← h0n]; exact normR_nonneg hg
  · have hpow_split : (normR (conjExp p) (Tlam lam g)) ^ (conjExp p) =
        (normR (conjExp p) (Tlam lam g)) ^ (conjExp p - 1) * normR (conjExp p) (Tlam lam g) := by
      rw [mul_comm, ← Real.rpow_one_add' (le_of_lt hposn) (by linarith : 1 + (conjExp p - 1) ≠ 0)]
      ring_nf
    rw [hpow_split] at hspec
    exact le_of_mul_le_mul_left hspec (Real.rpow_pos_of_pos hposn _)

/-- Full Hölder duality for `Tlam`: dual operator norm `≤ 1` implies primal operator norm `≤ 1`. -/
private lemma primal_of_dual {m : ℕ} (hm : 2 ≤ m) {lam : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hdual : ∀ g : Fin m → ℝ, (∀ i, 0 ≤ g i) →
      normR (conjExp p) (Tlam lam g) ≤ normR (conjExp q) g) :
    ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → normR q (Tlam lam f) ≤ normR p f := by
  intro f hf
  have hm0 : 0 < m := by omega
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  have hq0 : 0 < q := by linarith
  have hTf_nn : ∀ y, 0 ≤ Tlam lam f y := Tlam_nonneg hm hlo hhi hf
  let g : Fin m → ℝ := fun y => (Tlam lam f y) ^ (q - 1)
  have hg_nn : ∀ y, 0 ≤ g y := fun y => Real.rpow_nonneg (hTf_nn y) _
  have h1 : (normR q (Tlam lam f)) ^ q = avg (fun x => f x * Tlam lam g x) := by
    rw [← Tlam_self_adjoint lam f g, normR_rpow hq0 hTf_nn]
    unfold avg meanPow
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [g]
    rcases (hTf_nn y).eq_or_lt with h0y | hposy
    · rw [← h0y, zero_mul, Real.zero_rpow (ne_of_gt hq0)]
    · rw [← Real.rpow_one_add' (le_of_lt hposy) (by linarith : 1 + (q - 1) ≠ 0)]
      ring_nf
  have h2 : avg (fun x => f x * Tlam lam g x) ≤ normR p f * normR (conjExp p) (Tlam lam g) :=
    holder_avg hm0 hp hf (Tlam_nonneg hm hlo hhi hg_nn)
  have h3 : normR (conjExp p) (Tlam lam g) ≤ normR (conjExp q) g := hdual g hg_nn
  have hgnorm : normR (conjExp q) g = (normR q (Tlam lam f)) ^ (q - 1) := by
    have hmp : meanPow (conjExp q) g = meanPow q (Tlam lam f) := by
      unfold meanPow
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [g]
      rw [← Real.rpow_mul (hTf_nn y), conjExp_sub_one_mul hq]
    unfold normR
    rw [hmp, ← Real.rpow_mul (meanPow_nonneg hTf_nn)]
    congr 1
    unfold conjExp
    field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]
  have hcomb : (normR q (Tlam lam f)) ^ q ≤ normR p f * (normR q (Tlam lam f)) ^ (q - 1) := by
    calc (normR q (Tlam lam f)) ^ q
        = avg (fun x => f x * Tlam lam g x) := h1
      _ ≤ normR p f * normR (conjExp p) (Tlam lam g) := h2
      _ ≤ normR p f * normR (conjExp q) g := mul_le_mul_of_nonneg_left h3 (normR_nonneg hf)
      _ = normR p f * (normR q (Tlam lam f)) ^ (q - 1) := by rw [hgnorm]
  rcases (normR_nonneg hTf_nn (r := q)).eq_or_lt with h0n | hposn
  · rw [← h0n]; exact normR_nonneg hf
  · have hpow_split : (normR q (Tlam lam f)) ^ q =
        normR q (Tlam lam f) * (normR q (Tlam lam f)) ^ (q - 1) := by
      rw [← Real.rpow_one_add' (le_of_lt hposn) (by linarith : 1 + (q - 1) ≠ 0)]
      ring_nf
    rw [hpow_split] at hcomb
    exact le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hposn _)

/-- Proposition 1(b): Full operator bound `‖T_λ f‖_q ≤ ‖f‖_p` for all `f ≥ 0` implies
    Nair's KL hypercontractivity ribbon inequality `inFullHypercontractivityRibbon P p q`. -/
private lemma ribbon_of_opnorm_le_one {m : ℕ} (hm : 2 ≤ m) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    let P := (qarySC m hm α h0 h1).joint ProbDist.uniform
    let lam := 1 - (m : ℝ) / ((m : ℝ) - 1) * α
    (∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → normR q (Tlam lam f) ≤ normR p f) →
    inFullHypercontractivityRibbon P p q := by
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  intro P lam hop
  refine ⟨hp, hpq, fun Q habs => ?_⟩
  have hm0 : 0 < m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  have hq' : 1 < conjExp q := conjExp_gt_one hq
  have hp0 : 0 < p := by linarith
  have hq'0 : 0 < conjExp q := by linarith
  have hlam_lo : -(1 / ((m : ℝ) - 1)) ≤ lam := by
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
    dsimp only [lam]
    have hle : (m : ℝ) / ((m : ℝ) - 1) * α ≤ (m : ℝ) / ((m : ℝ) - 1) * 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hident : 1 - (m : ℝ) / ((m : ℝ) - 1) * 1 = -(1 / ((m : ℝ) - 1)) := by
      field_simp [ne_of_gt hm1]; ring
    linarith
  have hlam_hi : lam ≤ 1 := by
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
    dsimp only [lam]
    have : 0 ≤ (m : ℝ) / ((m : ℝ) - 1) * α := by positivity
    linarith
  obtain ⟨hfst, hsnd⟩ := qsc_joint_marginals hm α h0 h1
  let f : Fin m → ℝ := fun x => (Q.fst.pmf x / P.fst.pmf x) ^ (1 / p)
  let g : Fin m → ℝ := fun y => (Q.snd.pmf y / P.snd.pmf y) ^ (1 / conjExp q)
  have hf_nn : ∀ x, 0 ≤ f x := fun x =>
    Real.rpow_nonneg (div_nonneg (Q.fst.nonneg x) (P.fst.nonneg x)) _
  have hg_nn : ∀ y, 0 ≤ g y := fun y =>
    Real.rpow_nonneg (div_nonneg (Q.snd.nonneg y) (P.snd.nonneg y)) _
  have hfnorm : normR p f = 1 := by
    unfold normR meanPow
    have hsum : (1 / (m : ℝ)) * ∑ x : Fin m, (f x) ^ p = 1 := by
      rw [Finset.mul_sum]
      have hterm : ∀ x : Fin m, (1 / (m : ℝ)) * (f x) ^ p = Q.fst.pmf x := by
        intro x
        dsimp only [f]
        rw [← Real.rpow_mul (div_nonneg (Q.fst.nonneg x) (P.fst.nonneg x)),
          one_div_mul_cancel (ne_of_gt hp0), Real.rpow_one, hfst x]
        field_simp [ne_of_gt hmpos]
      simp_rw [hterm, Q.fst.sum_one]
    rw [hsum, Real.one_rpow]
  have hgnorm : normR (conjExp q) g = 1 := by
    unfold normR meanPow
    have hsum : (1 / (m : ℝ)) * ∑ y : Fin m, (g y) ^ (conjExp q) = 1 := by
      rw [Finset.mul_sum]
      have hterm : ∀ y : Fin m, (1 / (m : ℝ)) * (g y) ^ (conjExp q) = Q.snd.pmf y := by
        intro y
        dsimp only [g]
        rw [← Real.rpow_mul (div_nonneg (Q.snd.nonneg y) (P.snd.nonneg y)),
          one_div_mul_cancel (ne_of_gt hq'0), Real.rpow_one, hsnd y]
        field_simp [ne_of_gt hmpos]
      simp_rw [hterm, Q.snd.sum_one]
    rw [hsum, Real.one_rpow]
  have hbilin : ∑ xy : Fin m × Fin m, P.pmf xy * f xy.1 * g xy.2 ≤ 1 := by
    rw [qsc_joint_bilinear hm α h0 h1 f g]
    calc avg (fun y => Tlam lam f y * g y)
        ≤ normR q (Tlam lam f) * normR (conjExp q) g :=
          holder_avg hm0 hq (Tlam_nonneg hm hlam_lo hlam_hi hf_nn) hg_nn
      _ ≤ normR p f * normR (conjExp q) g :=
          mul_le_mul_of_nonneg_right (hop f hf_nn) (normR_nonneg hg_nn)
      _ = 1 := by rw [hfnorm, hgnorm, mul_one]
  -- Pointwise Gibbs inequality via `Real.log_le_sub_one_of_pos`
  have hpt : ∀ xy : Fin m × Fin m,
      (if Q.pmf xy ≤ 0 then 0 else
        Q.pmf xy * ((1 / p) * Real.log (Q.fst.pmf xy.1 / P.fst.pmf xy.1) +
          (1 - 1 / q) * Real.log (Q.snd.pmf xy.2 / P.snd.pmf xy.2) -
          Real.log (Q.pmf xy / P.pmf xy))) ≤
      P.pmf xy * f xy.1 * g xy.2 - Q.pmf xy := by
    intro xy
    split_ifs with hQ0
    · have hQeq : Q.pmf xy = 0 := le_antisymm hQ0 (Q.nonneg xy)
      rw [hQeq, sub_zero]
      exact mul_nonneg (mul_nonneg (P.nonneg xy) (hf_nn xy.1)) (hg_nn xy.2)
    · have hQpos : 0 < Q.pmf xy := lt_of_not_ge hQ0
      have hPpos : 0 < P.pmf xy := by
        rcases (P.nonneg xy).eq_or_lt with hP0 | hPpos
        · exfalso; exact ne_of_gt hQpos (habs xy hP0.symm)
        · exact hPpos
      have hQx_pos : 0 < Q.fst.pmf xy.1 := by
        calc 0 < Q.pmf xy := hQpos
          _ ≤ ∑ b : Fin m, Q.pmf (xy.1, b) :=
            Finset.single_le_sum (fun b _ => Q.nonneg (xy.1, b)) (Finset.mem_univ xy.2)
      have hQy_pos : 0 < Q.snd.pmf xy.2 := by
        calc 0 < Q.pmf xy := hQpos
          _ ≤ ∑ a : Fin m, Q.pmf (a, xy.2) :=
            Finset.single_le_sum (fun a _ => Q.nonneg (a, xy.2)) (Finset.mem_univ xy.1)
      have hPx_pos : 0 < P.fst.pmf xy.1 := by rw [hfst]; positivity
      have hPy_pos : 0 < P.snd.pmf xy.2 := by rw [hsnd]; positivity
      have hfpos : 0 < f xy.1 := Real.rpow_pos_of_pos (div_pos hQx_pos hPx_pos) _
      have hgpos : 0 < g xy.2 := Real.rpow_pos_of_pos (div_pos hQy_pos hPy_pos) _
      have hratio_pos : 0 < P.pmf xy * f xy.1 * g xy.2 / Q.pmf xy := by positivity
      have hlog := Real.log_le_sub_one_of_pos hratio_pos
      have hlog_eq : Real.log (P.pmf xy * f xy.1 * g xy.2 / Q.pmf xy) =
          (1 / p) * Real.log (Q.fst.pmf xy.1 / P.fst.pmf xy.1) +
          (1 - 1 / q) * Real.log (Q.snd.pmf xy.2 / P.snd.pmf xy.2) -
          Real.log (Q.pmf xy / P.pmf xy) := by
        rw [Real.log_div (ne_of_gt (mul_pos (mul_pos hPpos hfpos) hgpos)) (ne_of_gt hQpos),
          Real.log_mul (ne_of_gt (mul_pos hPpos hfpos)) (ne_of_gt hgpos),
          Real.log_mul (ne_of_gt hPpos) (ne_of_gt hfpos),
          Real.log_div (ne_of_gt hQpos) (ne_of_gt hPpos)]
        have hlf : Real.log (f xy.1) = (1 / p) * Real.log (Q.fst.pmf xy.1 / P.fst.pmf xy.1) := by
          dsimp only [f]
          rw [Real.log_rpow (div_pos hQx_pos hPx_pos)]
        have hlg : Real.log (g xy.2) = (1 - 1 / q) * Real.log (Q.snd.pmf xy.2 / P.snd.pmf xy.2) := by
          dsimp only [g]
          rw [Real.log_rpow (div_pos hQy_pos hPy_pos)]
          have : 1 / conjExp q = 1 - 1 / q := by linarith [conjExp_inv_add hq]
          rw [this]
        rw [hlf, hlg]; ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hQpos)
      have hrhs_eq : Q.pmf xy * (P.pmf xy * f xy.1 * g xy.2 / Q.pmf xy - 1) =
          P.pmf xy * f xy.1 * g xy.2 - Q.pmf xy := by
        field_simp [ne_of_gt hQpos]
      linarith
  have hsum_le : ∑ xy : Fin m × Fin m,
      (if Q.pmf xy ≤ 0 then 0 else
        Q.pmf xy * ((1 / p) * Real.log (Q.fst.pmf xy.1 / P.fst.pmf xy.1) +
          (1 - 1 / q) * Real.log (Q.snd.pmf xy.2 / P.snd.pmf xy.2) -
          Real.log (Q.pmf xy / P.pmf xy))) ≤ 0 := by
    calc _ ≤ ∑ xy : Fin m × Fin m, (P.pmf xy * f xy.1 * g xy.2 - Q.pmf xy) :=
          Finset.sum_le_sum fun xy _ => hpt xy
      _ = (∑ xy : Fin m × Fin m, P.pmf xy * f xy.1 * g xy.2) - ∑ xy : Fin m × Fin m, Q.pmf xy := by
          rw [Finset.sum_sub_distrib]
      _ ≤ 1 - 1 := by rw [Q.sum_one]; linarith
      _ = 0 := sub_self 1
  -- Identify the sum with `(ln 2) * ((1/p) D(Q_X‖P_X) + (1 - 1/q) D(Q_Y‖P_Y) - D(Q‖P))`
  have hkl_id : ∑ xy : Fin m × Fin m,
      (if Q.pmf xy ≤ 0 then 0 else
        Q.pmf xy * ((1 / p) * Real.log (Q.fst.pmf xy.1 / P.fst.pmf xy.1) +
          (1 - 1 / q) * Real.log (Q.snd.pmf xy.2 / P.snd.pmf xy.2) -
          Real.log (Q.pmf xy / P.pmf xy))) =
      Real.log 2 * ((1 / p) * klDivergence Q.fst P.fst +
        (1 - 1 / q) * klDivergence Q.snd P.snd - klDivergence Q P) := by
    have hsplit : ∀ xy : Fin m × Fin m,
        (if Q.pmf xy ≤ 0 then 0 else
          Q.pmf xy * ((1 / p) * Real.log (Q.fst.pmf xy.1 / P.fst.pmf xy.1) +
            (1 - 1 / q) * Real.log (Q.snd.pmf xy.2 / P.snd.pmf xy.2) -
            Real.log (Q.pmf xy / P.pmf xy))) =
        (1 / p) * (Q.pmf xy * Real.log (Q.fst.pmf xy.1 / P.fst.pmf xy.1)) +
        (1 - 1 / q) * (Q.pmf xy * Real.log (Q.snd.pmf xy.2 / P.snd.pmf xy.2)) -
        (if Q.pmf xy ≤ 0 then 0 else Q.pmf xy * Real.log (Q.pmf xy / P.pmf xy)) := by
      intro xy
      split_ifs with hQ0
      · have hQeq : Q.pmf xy = 0 := le_antisymm hQ0 (Q.nonneg xy)
        simp [hQeq]
      · ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_fst : ∑ xy : Fin m × Fin m, Q.pmf xy * Real.log (Q.fst.pmf xy.1 / P.fst.pmf xy.1) =
        Real.log 2 * klDivergence Q.fst P.fst := by
      rw [Fintype.sum_prod_type]
      unfold klDivergence log2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      rw [← Finset.sum_mul]
      change Q.fst.pmf x * Real.log (Q.fst.pmf x / P.fst.pmf x) = _
      split_ifs with hx0
      · have hx : Q.fst.pmf x = 0 := le_antisymm hx0 (Q.fst.nonneg x)
        simp [hx]
      · field_simp [ne_of_gt log_two_pos]
    have hsum_snd : ∑ xy : Fin m × Fin m, Q.pmf xy * Real.log (Q.snd.pmf xy.2 / P.snd.pmf xy.2) =
        Real.log 2 * klDivergence Q.snd P.snd := by
      rw [Fintype.sum_prod_type_right]
      unfold klDivergence log2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only
      rw [← Finset.sum_mul]
      change Q.snd.pmf y * Real.log (Q.snd.pmf y / P.snd.pmf y) = _
      split_ifs with hy0
      · have hy : Q.snd.pmf y = 0 := le_antisymm hy0 (Q.snd.nonneg y)
        simp [hy]
      · field_simp [ne_of_gt log_two_pos]
    have hsum_joint : ∑ xy : Fin m × Fin m,
        (if Q.pmf xy ≤ 0 then 0 else Q.pmf xy * Real.log (Q.pmf xy / P.pmf xy)) =
        Real.log 2 * klDivergence Q P := by
      unfold klDivergence log2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xy _ => ?_
      split_ifs
      · simp
      · field_simp [ne_of_gt log_two_pos]
    rw [hsum_fst, hsum_snd, hsum_joint]
    ring
  rw [hkl_id] at hsum_le
  have hdiff : (1 / p) * klDivergence Q.fst P.fst +
      (1 - 1 / q) * klDivergence Q.snd P.snd - klDivergence Q P ≤ 0 :=
    nonpos_of_mul_nonpos_right hsum_le log_two_pos
  linarith

/-! ### Section 3: Boundary Cases (`p = q`, `λ = 0`, `λ = 1`) -/

/-- Boundary case `p = q`: doubly stochastic Jensen gives `‖T_λ f‖_p ≤ ‖f‖_p`. -/
private lemma opnorm_p_eq_q {m : ℕ} (hm : 2 ≤ m) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p : ℝ} (hp : 1 < p) (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    let lam := 1 - (m : ℝ) / ((m : ℝ) - 1) * α
    normR p (Tlam lam f) ≤ normR p f := by
  intro lam
  have hm0 : 0 < m := by omega
  have hp0 : 0 < p := by linarith
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) := convexOn_rpow (le_of_lt hp)
  have hrow : ∀ y : Fin m, (Tlam lam f y) ^ p ≤
      ∑ x : Fin m, (qarySC m hm α h0 h1).trans x y * (f x) ^ p := by
    intro y
    rw [Tlam_eq_sum_trans hm α h0 h1 f y]
    have hw1 : ∑ x : Fin m, (qarySC m hm α h0 h1).trans x y = 1 := by
      have hsymm : ∀ x : Fin m, (qarySC m hm α h0 h1).trans x y = (qarySC m hm α h0 h1).trans y x := by
        intro x; simp only [qarySC]; by_cases h : y = x <;> simp [h, eq_comm]
      simp_rw [hsymm, (qarySC m hm α h0 h1).sum_one]
    have hj := hconv.map_sum_le
      (fun x _ => (qarySC m hm α h0 h1).nonneg x y) hw1 (fun x _ => hf x)
    simpa only [smul_eq_mul] using hj
  have hmp : meanPow p (Tlam lam f) ≤ meanPow p f := by
    unfold meanPow
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ y : Fin m, (Tlam lam f y) ^ p
        ≤ ∑ y : Fin m, ∑ x : Fin m, (qarySC m hm α h0 h1).trans x y * (f x) ^ p :=
          Finset.sum_le_sum fun y _ => hrow y
      _ = ∑ x : Fin m, ∑ y : Fin m, (qarySC m hm α h0 h1).trans x y * (f x) ^ p :=
          Finset.sum_comm
      _ = ∑ x : Fin m, (f x) ^ p := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_mul, (qarySC m hm α h0 h1).sum_one, one_mul]
  exact Real.rpow_le_rpow (meanPow_nonneg fun y => by
    rw [Tlam_eq_sum_trans hm α h0 h1 f y]
    exact Finset.sum_nonneg fun x _ => mul_nonneg ((qarySC m hm α h0 h1).nonneg x y) (hf x))
    hmp (le_of_lt (one_div_pos.mpr hp0))

/-- Boundary case `λ = 0`: `T_0 f` is constant equal to `avg f`, so `‖T_0 f‖_q ≤ ‖f‖_p`. -/
private lemma opnorm_lam_zero {m : ℕ} (hm : 0 < m) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    normR q (Tlam 0 f) ≤ normR p f := by
  have hq0 : 0 < q := by linarith
  have hTf : Tlam 0 f = fun _ => avg f := by
    ext y; simp [Tlam]
  rw [hTf, normR_const hm hq0 (avg_nonneg hf)]
  exact avg_le_normR hm (le_of_lt hp) hf

/-- Boundary case `λ = 1` with `p < q` contradicts the two-valued test on `e_0`. -/
private lemma false_of_lam_one_lt {m : ℕ} (hm : 3 ≤ m) {p q : ℝ} (hp : 1 < p) (hpq : p < q)
    (h2v : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → IsTwoValued f → normR q (Tlam 1 f) ≤ normR p f) :
    False := by
  have hm0 : 0 < m := by omega
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by
    have : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  let i0 : Fin m := ⟨0, hm0⟩
  let f : Fin m → ℝ := fun i => if i = i0 then 1 else 0
  have hf_nn : ∀ i, 0 ≤ f i := fun i => by dsimp only [f]; split_ifs <;> norm_num
  have hf_2v : IsTwoValued f := ⟨1, 0, fun i => by dsimp only [f]; split_ifs <;> simp⟩
  have h := h2v f hf_nn hf_2v
  have hT1 : Tlam 1 f = f := by ext y; simp [Tlam]
  rw [hT1] at h
  have hmp : ∀ r : ℝ, 0 < r → meanPow r f = 1 / (m : ℝ) := by
    intro r hr
    unfold meanPow
    have hsum : ∑ i : Fin m, (f i) ^ r = 1 := by
      have : ∀ i : Fin m, (f i) ^ r = if i = i0 then 1 else 0 := by
        intro i; dsimp only [f]; split_ifs
        · exact Real.one_rpow r
        · exact Real.zero_rpow (ne_of_gt hr)
      simp [this]
    rw [hsum, mul_one]
  unfold normR at h
  rw [hmp q (by linarith), hmp p (by linarith)] at h
  have hinv_pos : 0 < 1 / (m : ℝ) := by positivity
  have hinv_lt1 : 1 / (m : ℝ) < 1 := (div_lt_one (by linarith)).mpr hm_gt1
  have hexp_lt : 1 / q < 1 / p := one_div_lt_one_div_of_lt (by linarith) hpq
  have hstrict : (1 / (m : ℝ)) ^ (1 / p) < (1 / (m : ℝ)) ^ (1 / q) :=
    Real.rpow_lt_rpow_of_exponent_gt hinv_pos hinv_lt1 hexp_lt
  linarith

/-! ### Section 4: Compact Simplex, Strict Positivity (Lemma 1), and Euler–Lagrange Equation -/

/-- The normalized nonnegative simplex `S = {f ∈ ℝ_{\ge 0}^m : avg f = 1}`. -/
private def simplex (m : ℕ) : Set (Fin m → ℝ) :=
  {f | (∀ i, 0 ≤ f i) ∧ avg f = 1}

private lemma one_mem_simplex {m : ℕ} (hm : 0 < m) : (fun _ : Fin m => (1 : ℝ)) ∈ simplex m :=
  ⟨fun _ => by norm_num, avg_const hm 1⟩

private lemma continuous_avg {m : ℕ} : Continuous (avg (m := m)) := by
  unfold avg
  have hsum : Continuous (fun f : Fin m → ℝ => ∑ i : Fin m, f i) := by
    refine Finset.induction_on (Finset.univ : Finset (Fin m)) (by simpa using continuous_const) ?_
    intro a s has hs
    simp_rw [Finset.sum_insert has]
    exact (continuous_apply a).add hs
  exact continuous_const.mul hsum

private lemma isCompact_simplex {m : ℕ} (hm : 0 < m) : IsCompact (simplex m) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) (m : ℝ))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed {f : Fin m → ℝ | avg f = 1} :=
    isClosed_eq continuous_avg continuous_const
  have heq : simplex m =
      Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) (m : ℝ)) ∩ {f | avg f = 1} := by
    ext f
    simp only [simplex, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hnn, havg⟩
      refine ⟨fun i => ⟨hnn i, ?_⟩, havg⟩
      have hsum : ∑ j : Fin m, f j = (m : ℝ) := by
        unfold avg at havg
        have := congrArg (fun x => (m : ℝ) * x) havg
        field_simp [ne_of_gt hm0] at this
        linarith
      calc f i ≤ ∑ j : Fin m, f j := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
        _ = (m : ℝ) := hsum
    · rintro ⟨hmem, havg⟩
      exact ⟨fun i => (hmem i).1, havg⟩
  rw [heq]
  exact hbox.inter_right hclosed

/-- Scale-invariant operator ratio `Φ(f) = ‖T_λ f‖_q / ‖f‖_p`. -/
private def Phi {m : ℕ} (lam p q : ℝ) (f : Fin m → ℝ) : ℝ :=
  normR q (Tlam lam f) / normR p f

private lemma Phi_smul {m : ℕ} (hm : 2 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1)
    (hp : 0 < p) (hq : 0 < q) {c : ℝ} (hc : 0 < c) {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) :
    Phi lam p q (fun i => c * f i) = Phi lam p q f := by
  have hT_smul : Tlam lam (fun i => c * f i) = fun y => c * Tlam lam f y := by
    ext y
    unfold Tlam avg
    rw [← Finset.mul_sum]; ring
  unfold Phi
  rw [hT_smul, normR_smul hq (le_of_lt hc) (Tlam_nonneg hm hlo hhi hf),
    normR_smul hp (le_of_lt hc) hf]
  exact mul_div_mul_left _ _ (ne_of_gt hc)

private lemma continuousOn_Phi {m : ℕ} (hm : 0 < m) (lam : ℝ) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) :
    ContinuousOn (Phi lam p q) (simplex m) := by
  have hcont_T : ∀ y : Fin m, Continuous (fun f : Fin m → ℝ => Tlam lam f y) := fun y =>
    (continuous_const.mul (continuous_apply y)).add (continuous_const.mul continuous_avg)
  have hcont_sum_num : Continuous (fun f : Fin m → ℝ => ∑ y : Fin m, (Tlam lam f y) ^ q) := by
    refine Finset.induction_on (Finset.univ : Finset (Fin m)) (by simpa using continuous_const) ?_
    intro a s has hs
    simp_rw [Finset.sum_insert has]
    exact ((hcont_T a).rpow_const fun _ => Or.inr (by linarith)).add hs
  have hcont_num : Continuous (fun f : Fin m → ℝ => normR q (Tlam lam f)) := by
    unfold normR meanPow
    exact (continuous_const.mul hcont_sum_num).rpow_const fun _ => Or.inr (by positivity)
  have hcont_sum_den : Continuous (fun f : Fin m → ℝ => ∑ i : Fin m, (f i) ^ p) := by
    refine Finset.induction_on (Finset.univ : Finset (Fin m)) (by simpa using continuous_const) ?_
    intro a s has hs
    simp_rw [Finset.sum_insert has]
    exact ((continuous_apply a).rpow_const fun _ => Or.inr (by linarith)).add hs
  have hcont_den : Continuous (fun f : Fin m → ℝ => normR p f) := by
    unfold normR meanPow
    exact (continuous_const.mul hcont_sum_den).rpow_const fun _ => Or.inr (by positivity)
  refine hcont_num.continuousOn.div hcont_den.continuousOn fun f hf => ?_
  have hge : 1 ≤ normR p f := by
    calc (1 : ℝ) = avg f := hf.2.symm
      _ ≤ normR p f := avg_le_normR hm (le_of_lt hp) hf.1
  linarith

private lemma exists_max_Phi {m : ℕ} (hm : 0 < m) (lam : ℝ) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) :
    ∃ f ∈ simplex m, IsMaxOn (Phi lam p q) (simplex m) f :=
  (isCompact_simplex hm).exists_isMaxOn ⟨fun _ => 1, one_mem_simplex hm⟩
    (continuousOn_Phi hm lam hp hq)

private lemma Phi_le_of_max_on_simplex {m : ℕ} (hm : 2 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1)
    (hp : 1 < p) (hq : 1 < q) {fstar : Fin m → ℝ}
    (hmax : IsMaxOn (Phi lam p q) (simplex m) fstar)
    {g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i) (havg : 0 < avg g) :
    Phi lam p q g ≤ Phi lam p q fstar := by
  have hm0 : 0 < m := by omega
  let c : ℝ := (avg g)⁻¹
  have hc : 0 < c := inv_pos.mpr havg
  let g' : Fin m → ℝ := fun i => c * g i
  have hg'_mem : g' ∈ simplex m := by
    refine ⟨fun i => mul_nonneg (le_of_lt hc) (hg i), ?_⟩
    unfold avg g'
    rw [← Finset.mul_sum]
    have : (1 / (m : ℝ)) * (c * ∑ i : Fin m, g i) = c * avg g := by unfold avg; ring
    rw [this, inv_mul_cancel₀ (ne_of_gt havg)]
  have heq : Phi lam p q g' = Phi lam p q g := Phi_smul hm hlo hhi (by linarith) (by linarith) hc hg
  rw [← heq]
  exact hmax hg'_mem

private lemma opnorm_le_one_of_max_le_one {m : ℕ} (hm : 2 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1)
    (hp : 1 < p) (hq : 1 < q) {fstar : Fin m → ℝ}
    (hmax : IsMaxOn (Phi lam p q) (simplex m) fstar)
    (hle1 : Phi lam p q fstar ≤ 1) :
    ∀ g : Fin m → ℝ, (∀ i, 0 ≤ g i) → normR q (Tlam lam g) ≤ normR p g := by
  have hm0 : 0 < m := by omega
  intro g hg
  rcases (avg_nonneg hg).eq_or_lt with h0 | hpos
  · have hgz : ∀ i, g i = 0 := by
      have hsum0 : ∑ i : Fin m, g i = 0 := by
        unfold avg at h0
        rcases mul_eq_zero.mp h0.symm with h1 | h2
        · exfalso; exact ne_of_gt (by positivity : (0 : ℝ) < 1 / (m : ℝ)) h1
        · exact h2
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hg j)).mp hsum0 i (Finset.mem_univ i)
    have hTz : ∀ y, Tlam lam g y = 0 := fun y => by simp [Tlam, avg, hgz]
    rw [(normR_eq_zero_iff hm0 (by linarith) (Tlam_nonneg hm hlo hhi hg)).mpr hTz]
    exact normR_nonneg hg
  · have hden : 0 < normR p g := lt_of_lt_of_le hpos (avg_le_normR hm0 (le_of_lt hp) hg)
    have hphi : Phi lam p q g ≤ 1 := le_trans (Phi_le_of_max_on_simplex hm hlo hhi hp hq hmax hg hpos) hle1
    unfold Phi at hphi
    exact (div_le_one hden).mp hphi

/-- Right derivative of `t ↦ (a + c * t) ^ r` at `0` within `[0, ∞)` for `r > 1`. -/
private lemma hasDerivWithinAt_rpow_linear_zero {r a c : ℝ} (hr : 1 < r)
    (hac : 0 < a ∨ (a = 0 ∧ 0 ≤ c)) :
    HasDerivWithinAt (fun t : ℝ => (a + c * t) ^ r) (r * a ^ (r - 1) * c) (Set.Ici 0) 0 := by
  rcases hac with ha | ⟨rfl, hc⟩
  · have hlin : HasDerivAt (fun t : ℝ => a + c * t) c 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add a
      simpa only [id_eq, mul_one] using h
    have ha0 : a + c * 0 ≠ 0 := by simp [ne_of_gt ha]
    have hpow := hlin.rpow_const (p := r) (Or.inl ha0)
    have heq : c * r * (a + c * 0) ^ (r - 1) = r * a ^ (r - 1) * c := by ring_nf
    rw [heq] at hpow
    exact hpow.hasDerivWithinAt
  · rw [Real.zero_rpow (by linarith : r - 1 ≠ 0), mul_zero, zero_mul]
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
      ext x; simp [lt_iff_le_and_ne, ne_comm]
    rw [hdiff]
    have hlim : Filter.Tendsto (fun t : ℝ => c ^ r * t ^ (r - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont : ContinuousAt (fun t : ℝ => c ^ r * t ^ (r - 1)) 0 :=
        continuousAt_const.mul ((continuousAt_id.rpow_const (Or.inr (by linarith))))
      have hval : c ^ r * (0 : ℝ) ^ (r - 1) = 0 := by
        rw [Real.zero_rpow (by linarith), mul_zero]
      have hcw : Filter.Tendsto (fun t : ℝ => c ^ r * t ^ (r - 1))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (c ^ r * (0 : ℝ) ^ (r - 1))) :=
        hcont.continuousWithinAt
      rwa [hval] at hcw
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    simp only [slope_def_field, zero_add, mul_zero, Real.zero_rpow (by linarith : r ≠ 0), sub_zero]
    rw [Real.mul_rpow hc (le_of_lt htpos)]
    have hdiv : t ^ r / t = t ^ (r - 1) := by
      rw [Real.rpow_sub htpos, Real.rpow_one]
    rw [mul_div_assoc, hdiv]

/-- Positive right derivative at `0` within `[0, ∞)` contradicts a maximum at `0` on `[0, ∞)`. -/
private lemma false_of_hasDerivWithinAt_pos_max {G : ℝ → ℝ} {d : ℝ}
    (hd : 0 < d) (hderiv : HasDerivWithinAt G d (Set.Ici 0) 0)
    (hmax : ∀ ε : ℝ, 0 ≤ ε → G ε ≤ G 0) : False := by
  have hdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext x; simp [lt_iff_le_and_ne, ne_comm]
  have htend : Filter.Tendsto (slope G 0) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds d) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
    rwa [hdiff] at h
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < slope G 0 ε :=
    htend.eventually (lt_mem_nhds hd)
  have hmem : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < ε := self_mem_nhdsWithin
  obtain ⟨ε, hεpos, hslope⟩ := (hmem.and hev).exists
  rw [slope_def_field, sub_zero] at hslope
  have hsub : G ε - G 0 ≤ 0 := sub_nonpos.mpr (hmax ε (le_of_lt hεpos))
  have hdiv : (G ε - G 0) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg hsub (le_of_lt hεpos)
  linarith

/-- **Lemma 1 (Strict Positivity of Global Maximizers):**
    For `m ≥ 3`, `1 < p < q`, and `λ ∈ [-1/(m-1), 1) \ {0}`, every global maximizer `f ∈ S`
    of `Φ` satisfies `f i > 0` and `(T_λ f) i > 0` for all `i : Fin m`. -/
private lemma positivity_of_maximizer {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam < 1) (hne : lam ≠ 0)
    (hp : 1 < p) (hpq : p < q) {f : Fin m → ℝ}
    (hf : f ∈ simplex m) (hmax : IsMaxOn (Phi lam p q) (simplex m) f) :
    (∀ i, 0 < f i) ∧ (∀ i, 0 < Tlam lam f i) := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hq : 1 < q := lt_trans hp hpq
  have hTf_nn : ∀ j, 0 ≤ Tlam lam f j := Tlam_nonneg hm2 hlo (le_of_lt hhi) hf.1
  have hB_ge1 : 1 ≤ meanPow q (Tlam lam f) := by
    calc (1 : ℝ) = (avg (Tlam lam f)) ^ q := by rw [Tlam_avg hm0, hf.2, Real.one_rpow]
      _ ≤ meanPow q (Tlam lam f) := avg_rpow_le_meanPow hm0 (le_of_lt hq) hTf_nn
  have hC_ge1 : 1 ≤ meanPow p f := by
    calc (1 : ℝ) = (avg f) ^ p := by rw [hf.2, Real.one_rpow]
      _ ≤ meanPow p f := avg_rpow_le_meanPow hm0 (le_of_lt hp) hf.1
  have hB_pos : 0 < meanPow q (Tlam lam f) := by linarith
  have hC_pos : 0 < meanPow p f := by linarith
  -- First show every coordinate `f i > 0`
  have hf_pos : ∀ i, 0 < f i := by
    intro i0
    by_contra hle
    have hfi0 : f i0 = 0 := le_antisymm (not_lt.mp hle) (hf.1 i0)
    let feps : ℝ → Fin m → ℝ := fun ε j => f j + if j = i0 then ε else 0
    let G : ℝ → ℝ := fun ε =>
      (1 / q) * Real.log (meanPow q (Tlam lam (feps ε))) -
      (1 / p) * Real.log (meanPow p (feps ε))
    -- `G(ε) ≤ G(0)` for all `ε ≥ 0`
    have hGmax : ∀ ε : ℝ, 0 ≤ ε → G ε ≤ G 0 := by
      intro ε hε
      have hfe_nn : ∀ j, 0 ≤ feps ε j := fun j => by
        dsimp only [feps]; split_ifs <;> linarith [hf.1 j]
      have hfe_avg : avg (feps ε) = 1 + ε / (m : ℝ) := by
        unfold avg feps
        rw [Finset.sum_add_distrib]
        have hsum_ite : ∑ j : Fin m, (if j = i0 then ε else 0) = ε := by simp
        rw [hsum_ite, mul_add]
        have : 1 / (m : ℝ) * ∑ j : Fin m, f j = 1 := hf.2
        rw [this]; ring
      have havg_pos : 0 < avg (feps ε) := by rw [hfe_avg]; positivity
      have hphi_le : Phi lam p q (feps ε) ≤ Phi lam p q f :=
        Phi_le_of_max_on_simplex hm2 hlo (le_of_lt hhi) hp hq hmax hfe_nn havg_pos
      have hTfe_nn : ∀ j, 0 ≤ Tlam lam (feps ε) j := Tlam_nonneg hm2 hlo (le_of_lt hhi) hfe_nn
      have hTfe_pos : 0 < meanPow q (Tlam lam (feps ε)) := by
        have h1 : (avg (Tlam lam (feps ε))) ^ q ≤ meanPow q (Tlam lam (feps ε)) :=
          avg_rpow_le_meanPow hm0 (le_of_lt hq) hTfe_nn
        rw [Tlam_avg hm0] at h1
        exact lt_of_lt_of_le (Real.rpow_pos_of_pos havg_pos q) h1
      have hfe_mp_pos : 0 < meanPow p (feps ε) := by
        have h1 : (avg (feps ε)) ^ p ≤ meanPow p (feps ε) :=
          avg_rpow_le_meanPow hm0 (le_of_lt hp) hfe_nn
        exact lt_of_lt_of_le (Real.rpow_pos_of_pos havg_pos p) h1
      have hphi_pos : 0 < Phi lam p q (feps ε) :=
        div_pos (Real.rpow_pos_of_pos hTfe_pos _) (Real.rpow_pos_of_pos hfe_mp_pos _)
      have hlog_le : Real.log (Phi lam p q (feps ε)) ≤ Real.log (Phi lam p q f) :=
        Real.log_le_log hphi_pos hphi_le
      have hG_eq : ∀ δ : ℝ, 0 ≤ δ →
          0 < meanPow q (Tlam lam (feps δ)) → 0 < meanPow p (feps δ) →
          Real.log (Phi lam p q (feps δ)) = G δ := by
        intro δ _ hBq hCp
        unfold Phi normR G
        rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hBq _))
            (ne_of_gt (Real.rpow_pos_of_pos hCp _)),
          Real.log_rpow hBq, Real.log_rpow hCp]
      have hfe0 : feps 0 = f := by ext j; simp [feps]
      rw [hG_eq ε hε hTfe_pos hfe_mp_pos] at hlog_le
      rw [← hfe0, hG_eq 0 le_rfl (by rwa [hfe0]) (by rwa [hfe0])] at hlog_le
      exact hlog_le
    -- Right derivative of `meanPow p (feps ε)` at `0` is `0`
    have hd_den : HasDerivWithinAt (fun ε => meanPow p (feps ε)) 0 (Set.Ici 0) 0 := by
      have hterm : ∀ j : Fin m, HasDerivWithinAt (fun ε => (feps ε j) ^ p) 0 (Set.Ici 0) 0 := by
        intro j
        by_cases hj : j = i0
        · subst hj
          have h := hasDerivWithinAt_rpow_linear_zero hp (a := 0) (c := 1) (Or.inr ⟨rfl, by norm_num⟩)
          rw [Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero, zero_mul] at h
          refine h.congr (fun ε _ => ?_) ?_
          · simp [feps, hfi0]
          · simp [feps, hfi0]
        · have : (fun ε => (feps ε j) ^ p) = fun _ => (f j) ^ p := by ext ε; simp [feps, hj]
          rw [this]
          exact hasDerivWithinAt_const 0 (Set.Ici 0) _
      have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun j _ => hterm j
      simpa [meanPow] using hsum.const_mul (1 / (m : ℝ))
    -- Right derivative of `meanPow q (Tlam lam (feps ε))` at `0`
    set B := meanPow q (Tlam lam f)
    set A := meanPow (q - 1) (Tlam lam f)
    have hTfe_eq : ∀ ε j, Tlam lam (feps ε) j =
        Tlam lam f j + ((if j = i0 then lam else 0) + (1 - lam) / (m : ℝ)) * ε := by
      intro ε j
      unfold Tlam avg feps
      rw [Finset.sum_add_distrib]
      have hsum_ite : ∑ k : Fin m, (if k = i0 then ε else 0) = ε := by simp
      rw [hsum_ite]
      split_ifs <;> ring
    have hTi0 : Tlam lam f i0 = 1 - lam := by
      unfold Tlam; rw [hfi0, hf.2]; ring
    have hd_num : HasDerivWithinAt (fun ε => meanPow q (Tlam lam (feps ε)))
        ((q / (m : ℝ)) * (lam * (1 - lam) ^ (q - 1) + (1 - lam) * A)) (Set.Ici 0) 0 := by
      have hterm : ∀ j : Fin m,
          HasDerivWithinAt (fun ε => (Tlam lam (feps ε) j) ^ q)
            (q * (Tlam lam f j) ^ (q - 1) * ((if j = i0 then lam else 0) + (1 - lam) / (m : ℝ)))
            (Set.Ici 0) 0 := by
        intro j
        have hac : 0 < Tlam lam f j ∨
            (Tlam lam f j = 0 ∧ 0 ≤ (if j = i0 then lam else 0) + (1 - lam) / (m : ℝ)) := by
          by_cases hj : j = i0
          · left; rw [hj, hTi0]; linarith
          · rcases (hTf_nn j).eq_or_lt with h0j | hposj
            · right; refine ⟨h0j.symm, ?_⟩; simp only [hj, ↓reduceIte, zero_add]; positivity
            · left; exact hposj
        have h := hasDerivWithinAt_rpow_linear_zero hq hac
        refine h.congr (fun ε _ => ?_) ?_
        · rw [hTfe_eq ε j]
        · rw [hTfe_eq 0 j]
      have hsum := (HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => hterm j).const_mul (1 / (m : ℝ))
      have hexp : ∑ j : Fin m,
          q * (Tlam lam f j) ^ (q - 1) * ((if j = i0 then lam else 0) + (1 - lam) / (m : ℝ)) =
          q * (lam * (1 - lam) ^ (q - 1) + (1 - lam) * A) := by
        have hsplit : ∀ j : Fin m,
            q * (Tlam lam f j) ^ (q - 1) * ((if j = i0 then lam else 0) + (1 - lam) / (m : ℝ)) =
            (if j = i0 then q * lam * (Tlam lam f j) ^ (q - 1) else 0) +
            q * ((1 - lam) / (m : ℝ)) * (Tlam lam f j) ^ (q - 1) := by
          intro j; split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        have h1 : ∑ j : Fin m, (if j = i0 then q * lam * (Tlam lam f j) ^ (q - 1) else 0) =
            q * lam * (1 - lam) ^ (q - 1) := by
          simp [hTi0]
        have h2 : ∑ j : Fin m, q * ((1 - lam) / (m : ℝ)) * (Tlam lam f j) ^ (q - 1) =
            q * (1 - lam) * A := by
          rw [← Finset.mul_sum]; unfold A meanPow; ring
        rw [h1, h2]; ring
      rw [hexp] at hsum
      have hval : 1 / (m : ℝ) * (q * (lam * (1 - lam) ^ (q - 1) + (1 - lam) * A)) =
          q / (m : ℝ) * (lam * (1 - lam) ^ (q - 1) + (1 - lam) * A) := by ring
      rw [hval] at hsum
      exact hsum
    -- Combine into right derivative of `G` at `0`
    have hd_G : HasDerivWithinAt G
        ((1 / ((m : ℝ) * B)) * (lam * (1 - lam) ^ (q - 1) + (1 - lam) * A)) (Set.Ici 0) 0 := by
      have hfe0 : feps 0 = f := by ext j; simp [feps]
      have hlog1 : HasDerivWithinAt (fun ε => (1 / q) * Real.log (meanPow q (Tlam lam (feps ε))))
          ((1 / q) * ((q / (m : ℝ)) * (lam * (1 - lam) ^ (q - 1) + (1 - lam) * A) / B))
          (Set.Ici 0) 0 := by
        have h := hd_num.log (by rw [hfe0]; exact ne_of_gt hB_pos)
        rw [hfe0] at h
        exact h.const_mul (1 / q)
      have hlog2 : HasDerivWithinAt (fun ε => (1 / p) * Real.log (meanPow p (feps ε)))
          0 (Set.Ici 0) 0 := by
        have h := hd_den.log (by rw [hfe0]; exact ne_of_gt hC_pos)
        simpa using h.const_mul (1 / p)
      have hsub := hlog1.fun_sub hlog2
      have hval : 1 / q * (q / (m : ℝ) * (lam * (1 - lam) ^ (q - 1) + (1 - lam) * A) / B) - 0 =
          1 / ((m : ℝ) * B) * (lam * (1 - lam) ^ (q - 1) + (1 - lam) * A) := by
        field_simp [show q ≠ 0 by linarith, ne_of_gt hmpos, ne_of_gt hB_pos]; ring
      rw [hval] at hsub
      exact hsub
    -- Show the right derivative is strictly positive
    have hd_pos : 0 < (1 / ((m : ℝ) * B)) * (lam * (1 - lam) ^ (q - 1) + (1 - lam) * A) := by
      refine mul_pos (by positivity) ?_
      rcases lt_or_gt_of_ne hne with hlam_neg | hlam_pos
      · set μ := -lam
        have hμ_pos : 0 < μ := by dsimp only [μ]; linarith
        have hμ_le : μ ≤ 1 / ((m : ℝ) - 1) := by dsimp only [μ]; linarith
        have h1mμ : 0 ≤ 1 - ((m : ℝ) - 1) * μ := by
          have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
          have := mul_le_mul_of_nonneg_left hμ_le (le_of_lt hm1)
          rw [mul_one_div_cancel (ne_of_gt hm1)] at this
          linarith
        have hAsplit : A = (1 / (m : ℝ)) * (1 + μ) ^ (q - 1) +
            (1 / (m : ℝ)) * ∑ j ∈ Finset.univ.erase i0, (Tlam lam f j) ^ (q - 1) := by
          unfold A meanPow
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0), hTi0]
          have : 1 - lam = 1 + μ := by dsimp only [μ]; ring
          rw [this]; ring
        have hdecomp : lam * (1 - lam) ^ (q - 1) + (1 - lam) * A =
            ((1 - ((m : ℝ) - 1) * μ) / (m : ℝ)) * (1 + μ) ^ (q - 1) +
            ((1 + μ) / (m : ℝ)) * ∑ j ∈ Finset.univ.erase i0, (Tlam lam f j) ^ (q - 1) := by
          rw [hAsplit]
          have hlam_eq : lam = -μ := by dsimp only [μ]; ring
          rw [hlam_eq]
          field_simp [ne_of_gt hmpos]
          ring
        rw [hdecomp]
        have hterm1 : 0 ≤ ((1 - ((m : ℝ) - 1) * μ) / (m : ℝ)) * (1 + μ) ^ (q - 1) :=
          mul_nonneg (div_nonneg h1mμ (le_of_lt hmpos)) (Real.rpow_nonneg (by linarith) _)
        -- At least one `j ≠ i0` has `Tlam lam f j > 0` (using `m ≥ 3`)
        have hex : ∃ j ∈ Finset.univ.erase i0, 0 < Tlam lam f j := by
          by_contra hall
          push Not at hall
          have hfj_ge : ∀ j ∈ Finset.univ.erase i0, (m : ℝ) ≤ f j := by
            intro j hj
            have hTz : Tlam lam f j = 0 := le_antisymm (hall j hj) (hTf_nn j)
            have hTeq : Tlam lam f j = 1 + μ - μ * f j := by
              unfold Tlam; rw [hf.2]; dsimp only [μ]; ring
            have hmul : μ * f j = 1 + μ := by linarith
            have hmμ : (m : ℝ) * μ ≤ 1 + μ := by linarith
            nlinarith
          have hsum_ge : ((m : ℝ) - 1) * (m : ℝ) ≤ ∑ j : Fin m, f j := by
            calc ((m : ℝ) - 1) * (m : ℝ)
                = ∑ _j ∈ Finset.univ.erase i0, (m : ℝ) := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
                    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
              _ ≤ ∑ j ∈ Finset.univ.erase i0, f j := Finset.sum_le_sum hfj_ge
              _ = ∑ j : Fin m, f j := by
                  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0), hfi0, zero_add]
          have hsum_eq : ∑ j : Fin m, f j = (m : ℝ) := by
            have := hf.2; unfold avg at this
            field_simp [ne_of_gt hmpos] at this; linarith
          nlinarith
        obtain ⟨j1, hj1_mem, hj1_pos⟩ := hex
        have hsum_pos : 0 < ∑ j ∈ Finset.univ.erase i0, (Tlam lam f j) ^ (q - 1) :=
          lt_of_lt_of_le (Real.rpow_pos_of_pos hj1_pos _)
            (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hTf_nn j) _) hj1_mem)
        have hterm2 : 0 < ((1 + μ) / (m : ℝ)) * ∑ j ∈ Finset.univ.erase i0, (Tlam lam f j) ^ (q - 1) :=
          mul_pos (div_pos (by linarith) hmpos) hsum_pos
        linarith
      · have h1 : 0 < lam * (1 - lam) ^ (q - 1) :=
          mul_pos hlam_pos (Real.rpow_pos_of_pos (by linarith) _)
        have h2 : 0 ≤ (1 - lam) * A := mul_nonneg (by linarith) (meanPow_nonneg hTf_nn)
        linarith
    exact false_of_hasDerivWithinAt_pos_max hd_pos hd_G hGmax
  -- Deduce `0 < Tlam lam f i` for all `i`
  refine ⟨hf_pos, fun i => ?_⟩
  rcases lt_or_gt_of_ne hne with hlam_neg | hlam_pos
  · set μ := -lam
    have hμ_pos : 0 < μ := by dsimp only [μ]; linarith
    have hμ_le : μ ≤ 1 / ((m : ℝ) - 1) := by dsimp only [μ]; linarith
    have hmμ : (m : ℝ) * μ ≤ 1 + μ := by
      have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have := mul_le_mul_of_nonneg_left hμ_le (le_of_lt hm1)
      rw [mul_one_div_cancel (ne_of_gt hm1)] at this
      linarith
    have hsum_eq : ∑ j : Fin m, f j = (m : ℝ) := by
      have := hf.2; unfold avg at this
      field_simp [ne_of_gt hmpos] at this; linarith
    have hfi_lt : f i < (m : ℝ) := by
      have herase_nonempty : (Finset.univ.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j, hj⟩ := herase_nonempty
      have hrest_pos : 0 < ∑ k ∈ Finset.univ.erase i, f k :=
        lt_of_lt_of_le (hf_pos j) (Finset.single_le_sum (fun k _ => hf.1 k) hj)
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)] at hsum_eq
      linarith
    have hTeq : Tlam lam f i = 1 + μ - μ * f i := by
      unfold Tlam; rw [hf.2]; dsimp only [μ]; ring
    rw [hTeq]
    nlinarith
  · unfold Tlam; rw [hf.2]; nlinarith [hf_pos i]

/-- Euler–Lagrange function `h(x) = c₁ x^{p-1} - λ (λ x + 1 - λ)^{q-1}`. -/
private def elH (lam p q c1 x : ℝ) : ℝ :=
  c1 * x ^ (p - 1) - lam * (lam * x + (1 - lam)) ^ (q - 1)

/-- Derivative `h'(x) = c₁ (p - 1) x^{p-2} - λ² (q - 1) (λ x + 1 - λ)^{q-2}`. -/
private def elH' (lam p q c1 x : ℝ) : ℝ :=
  c1 * (p - 1) * x ^ (p - 2) - lam ^ 2 * (q - 1) * (lam * x + (1 - lam)) ^ (q - 2)

private lemma hasDerivAt_elH {lam p q c1 x : ℝ} (hx : 0 < x) (hu : 0 < lam * x + (1 - lam)) :
    HasDerivAt (elH lam p q c1) (elH' lam p q c1 x) x := by
  have h1 : HasDerivAt (fun t : ℝ => c1 * t ^ (p - 1)) (c1 * (p - 1) * x ^ (p - 2)) x := by
    have h := ((hasDerivAt_id x).rpow_const (p := p - 1) (Or.inl (ne_of_gt hx))).const_mul c1
    have heq : c1 * (1 * (p - 1) * id x ^ (p - 1 - 1)) = c1 * (p - 1) * x ^ (p - 2) := by
      simp only [id_eq]; rw [show p - 1 - 1 = p - 2 by ring]; ring
    rw [heq] at h
    exact h
  have h2 : HasDerivAt (fun t : ℝ => lam * (lam * t + (1 - lam)) ^ (q - 1))
      (lam ^ 2 * (q - 1) * (lam * x + (1 - lam)) ^ (q - 2)) x := by
    have hlin : HasDerivAt (fun t : ℝ => lam * t + (1 - lam)) lam x := by
      have h := ((hasDerivAt_id x).const_mul lam).add_const (1 - lam)
      simpa only [id_eq, mul_one] using h
    have hpow := (hlin.rpow_const (p := q - 1) (Or.inl (ne_of_gt hu))).const_mul lam
    have heq : lam * (lam * (q - 1) * (lam * x + (1 - lam)) ^ (q - 1 - 1)) =
        lam ^ 2 * (q - 1) * (lam * x + (1 - lam)) ^ (q - 2) := by
      rw [show q - 1 - 1 = q - 2 by ring]; ring
    rw [heq] at hpow
    exact hpow
  exact h1.fun_sub h2

/-- First-order Euler–Lagrange stationarity at a strictly positive global maximizer `f ∈ S`. -/
private lemma euler_lagrange_of_maximizer {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam < 1) (hne : lam ≠ 0)
    (hp : 1 < p) (hpq : p < q) {f : Fin m → ℝ}
    (hf : f ∈ simplex m) (hmax : IsMaxOn (Phi lam p q) (simplex m) f) :
    let A := meanPow (q - 1) (Tlam lam f)
    let B := meanPow q (Tlam lam f)
    let C := meanPow p f
    0 < A ∧ 1 ≤ B ∧ 1 ≤ C ∧
    (∀ i, 0 < f i) ∧ (∀ i, 0 < Tlam lam f i) ∧
    (∀ i, elH lam p q (B / C) (f i) = (1 - lam) * A) := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hq : 1 < q := lt_trans hp hpq
  obtain ⟨hf_pos, hTf_pos⟩ := positivity_of_maximizer hm hlo hhi hne hp hpq hf hmax
  intro A B C
  have hA_pos : 0 < A := by
    unfold A meanPow
    have h0 : Fin m := ⟨0, hm0⟩
    refine mul_pos (by positivity) ?_
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (hTf_pos h0) _)
      (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (le_of_lt (hTf_pos j)) _) (Finset.mem_univ h0))
  have hB_ge1 : 1 ≤ B := by
    calc (1 : ℝ) = (avg (Tlam lam f)) ^ q := by rw [Tlam_avg hm0, hf.2, Real.one_rpow]
      _ ≤ B := avg_rpow_le_meanPow hm0 (le_of_lt hq) (fun j => le_of_lt (hTf_pos j))
  have hC_ge1 : 1 ≤ C := by
    calc (1 : ℝ) = (avg f) ^ p := by rw [hf.2, Real.one_rpow]
      _ ≤ C := avg_rpow_le_meanPow hm0 (le_of_lt hp) hf.1
  have hB_pos : 0 < B := by linarith
  have hC_pos : 0 < C := by linarith
  refine ⟨hA_pos, hB_ge1, hC_ge1, hf_pos, hTf_pos, fun i0 => ?_⟩
  let feps : ℝ → Fin m → ℝ := fun ε j => f j + if j = i0 then ε else 0
  let G : ℝ → ℝ := fun ε =>
    (1 / q) * Real.log (meanPow q (Tlam lam (feps ε))) -
    (1 / p) * Real.log (meanPow p (feps ε))
  -- `G` has a local maximum at `0`
  have hloc : IsLocalMax G 0 := by
    have hδ : 0 < f i0 := hf_pos i0
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    have hfe_pos : ∀ j, 0 < feps ε j := by
      intro j; dsimp only [feps]; split_ifs with hj
      · subst hj; linarith [(abs_lt.mp hε).1]
      · linarith [hf_pos j]
    have hfe_nn : ∀ j, 0 ≤ feps ε j := fun j => le_of_lt (hfe_pos j)
    have havg_pos : 0 < avg (feps ε) := by
      unfold avg
      have h0 : Fin m := ⟨0, hm0⟩
      exact mul_pos (by positivity) (lt_of_lt_of_le (hfe_pos h0)
        (Finset.single_le_sum (fun j _ => hfe_nn j) (Finset.mem_univ h0)))
    have hphi_le : Phi lam p q (feps ε) ≤ Phi lam p q f :=
      Phi_le_of_max_on_simplex hm2 hlo (le_of_lt hhi) hp hq hmax hfe_nn havg_pos
    have hTfe_nn : ∀ j, 0 ≤ Tlam lam (feps ε) j := Tlam_nonneg hm2 hlo (le_of_lt hhi) hfe_nn
    have hTfe_pos : 0 < meanPow q (Tlam lam (feps ε)) := by
      have h1 : (avg (Tlam lam (feps ε))) ^ q ≤ meanPow q (Tlam lam (feps ε)) :=
        avg_rpow_le_meanPow hm0 (le_of_lt hq) hTfe_nn
      rw [Tlam_avg hm0] at h1
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos havg_pos q) h1
    have hfe_mp_pos : 0 < meanPow p (feps ε) := by
      have h1 : (avg (feps ε)) ^ p ≤ meanPow p (feps ε) :=
        avg_rpow_le_meanPow hm0 (le_of_lt hp) hfe_nn
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos havg_pos p) h1
    have hphi_pos : 0 < Phi lam p q (feps ε) :=
      div_pos (Real.rpow_pos_of_pos hTfe_pos _) (Real.rpow_pos_of_pos hfe_mp_pos _)
    have hlog_le : Real.log (Phi lam p q (feps ε)) ≤ Real.log (Phi lam p q f) :=
      Real.log_le_log hphi_pos hphi_le
    have hfe0 : feps 0 = f := by ext j; simp [feps]
    have hG_eps : Real.log (Phi lam p q (feps ε)) = G ε := by
      unfold Phi normR G
      rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hTfe_pos _))
          (ne_of_gt (Real.rpow_pos_of_pos hfe_mp_pos _)),
        Real.log_rpow hTfe_pos, Real.log_rpow hfe_mp_pos]
    have hG_0 : Real.log (Phi lam p q f) = G 0 := by
      unfold Phi normR G
      rw [hfe0, Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hB_pos _))
          (ne_of_gt (Real.rpow_pos_of_pos hC_pos _)),
        Real.log_rpow hB_pos, Real.log_rpow hC_pos]
    linarith
  -- Compute two-sided derivative of `G` at `0`
  have hfe0 : feps 0 = f := by ext j; simp [feps]
  have hd_den : HasDerivAt (fun ε => meanPow p (feps ε))
      ((p / (m : ℝ)) * (f i0) ^ (p - 1)) 0 := by
    have hterm : ∀ j : Fin m, HasDerivAt (fun ε => (feps ε j) ^ p)
        (if j = i0 then p * (f i0) ^ (p - 1) else 0) 0 := by
      intro j
      by_cases hj : j = i0
      · subst hj
        have hlin : HasDerivAt (fun ε : ℝ => f j + ε) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (f j)
        have hpow := hlin.rpow_const (p := p) (Or.inl (by simp [ne_of_gt (hf_pos j)]))
        have heq : 1 * p * (f j + 0) ^ (p - 1) = if j = j then p * (f j) ^ (p - 1) else 0 := by simp
        rw [heq] at hpow
        refine hpow.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_)
        simp [feps]
      · have : (fun ε => (feps ε j) ^ p) = fun _ => (f j) ^ p := by ext ε; simp [feps, hj]
        rw [this]; simp only [hj, ↓reduceIte]; exact hasDerivAt_const 0 _
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j).const_mul (1 / (m : ℝ))
    have hval : 1 / (m : ℝ) * ∑ j : Fin m, (if j = i0 then p * (f i0) ^ (p - 1) else 0) =
        p / (m : ℝ) * (f i0) ^ (p - 1) := by
      simp; ring
    rw [hval] at hsum
    exact hsum
  have hTfe_eq : ∀ ε j, Tlam lam (feps ε) j =
      Tlam lam f j + ((if j = i0 then lam else 0) + (1 - lam) / (m : ℝ)) * ε := by
    intro ε j
    unfold Tlam avg feps
    rw [Finset.sum_add_distrib]
    have hsum_ite : ∑ k : Fin m, (if k = i0 then ε else 0) = ε := by simp
    rw [hsum_ite]
    split_ifs <;> ring
  have hd_num : HasDerivAt (fun ε => meanPow q (Tlam lam (feps ε)))
      ((q / (m : ℝ)) * (lam * (Tlam lam f i0) ^ (q - 1) + (1 - lam) * A)) 0 := by
    have hterm : ∀ j : Fin m, HasDerivAt (fun ε => (Tlam lam (feps ε) j) ^ q)
        (q * (Tlam lam f j) ^ (q - 1) * ((if j = i0 then lam else 0) + (1 - lam) / (m : ℝ))) 0 := by
      intro j
      set cj : ℝ := (if j = i0 then lam else 0) + (1 - lam) / (m : ℝ)
      have hlin : HasDerivAt (fun ε : ℝ => Tlam lam f j + cj * ε) cj 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).const_mul cj).const_add (Tlam lam f j)
        simpa only [id_eq, mul_one] using h
      have hpow := hlin.rpow_const (p := q) (Or.inl (by simp [ne_of_gt (hTf_pos j)]))
      have heq : cj * q * (Tlam lam f j + cj * 0) ^ (q - 1) = q * (Tlam lam f j) ^ (q - 1) * cj := by
        ring_nf
      rw [heq] at hpow
      refine hpow.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_)
      dsimp only [cj]
      rw [hTfe_eq ε j]
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j).const_mul (1 / (m : ℝ))
    have hexp : ∑ j : Fin m,
        q * (Tlam lam f j) ^ (q - 1) * ((if j = i0 then lam else 0) + (1 - lam) / (m : ℝ)) =
        q * (lam * (Tlam lam f i0) ^ (q - 1) + (1 - lam) * A) := by
      have hsplit : ∀ j : Fin m,
          q * (Tlam lam f j) ^ (q - 1) * ((if j = i0 then lam else 0) + (1 - lam) / (m : ℝ)) =
          (if j = i0 then q * lam * (Tlam lam f j) ^ (q - 1) else 0) +
          q * ((1 - lam) / (m : ℝ)) * (Tlam lam f j) ^ (q - 1) := by
        intro j; split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin m, (if j = i0 then q * lam * (Tlam lam f j) ^ (q - 1) else 0) =
          q * lam * (Tlam lam f i0) ^ (q - 1) := by simp
      have h2 : ∑ j : Fin m, q * ((1 - lam) / (m : ℝ)) * (Tlam lam f j) ^ (q - 1) =
          q * (1 - lam) * A := by
        rw [← Finset.mul_sum]; unfold A meanPow; ring
      rw [h1, h2]; ring
    rw [hexp] at hsum
    have hval : 1 / (m : ℝ) * (q * (lam * (Tlam lam f i0) ^ (q - 1) + (1 - lam) * A)) =
        q / (m : ℝ) * (lam * (Tlam lam f i0) ^ (q - 1) + (1 - lam) * A) := by ring
    rw [hval] at hsum
    exact hsum
  have hd_G : HasDerivAt G
      ((lam * (Tlam lam f i0) ^ (q - 1) + (1 - lam) * A) / ((m : ℝ) * B) -
       (f i0) ^ (p - 1) / ((m : ℝ) * C)) 0 := by
    have h1 : HasDerivAt (fun ε => (1 / q) * Real.log (meanPow q (Tlam lam (feps ε))))
        ((1 / q) * ((q / (m : ℝ)) * (lam * (Tlam lam f i0) ^ (q - 1) + (1 - lam) * A) / B)) 0 := by
      have h := hd_num.log (by rw [hfe0]; exact ne_of_gt hB_pos)
      rw [hfe0] at h
      exact h.const_mul (1 / q)
    have h2 : HasDerivAt (fun ε => (1 / p) * Real.log (meanPow p (feps ε)))
        ((1 / p) * ((p / (m : ℝ)) * (f i0) ^ (p - 1) / C)) 0 := by
      have h := hd_den.log (by rw [hfe0]; exact ne_of_gt hC_pos)
      rw [hfe0] at h
      exact h.const_mul (1 / p)
    convert h1.sub h2 using 1
    field_simp [show p ≠ 0 by linarith, show q ≠ 0 by linarith, ne_of_gt hmpos,
      ne_of_gt hB_pos, ne_of_gt hC_pos]
  have hzero : (lam * (Tlam lam f i0) ^ (q - 1) + (1 - lam) * A) / ((m : ℝ) * B) -
      (f i0) ^ (p - 1) / ((m : ℝ) * C) = 0 := hloc.hasDerivAt_eq_zero hd_G
  have hTi0 : Tlam lam f i0 = lam * f i0 + (1 - lam) := by unfold Tlam; rw [hf.2, mul_one]
  rw [hTi0] at hzero
  unfold elH
  have hmB : (m : ℝ) * B ≠ 0 := mul_ne_zero (ne_of_gt hmpos) (ne_of_gt hB_pos)
  have hmC : (m : ℝ) * C ≠ 0 := mul_ne_zero (ne_of_gt hmpos) (ne_of_gt hC_pos)
  field_simp [hmB, hmC, ne_of_gt hC_pos] at hzero ⊢
  nlinarith

/-! ### Section 5: Root Counting and Two-Valued Operator-Norm Extremality (Theorem 2) -/

/-- Auxiliary log-ratio `ψ(x) = (q - 2) ln(λ x + 1 - λ) - (p - 2) ln x`. -/
private def psiFun (lam p q x : ℝ) : ℝ :=
  (q - 2) * Real.log (lam * x + (1 - lam)) - (p - 2) * Real.log x

private lemma hasDerivAt_psiFun {lam p q x : ℝ} (hx : 0 < x) (hu : 0 < lam * x + (1 - lam)) :
    HasDerivAt (psiFun lam p q)
      (((q - p) * lam * x - (p - 2) * (1 - lam)) / (x * (lam * x + (1 - lam)))) x := by
  have h1 : HasDerivAt (fun t : ℝ => (q - 2) * Real.log (lam * t + (1 - lam)))
      ((q - 2) * (lam / (lam * x + (1 - lam)))) x := by
    have hlin : HasDerivAt (fun t : ℝ => lam * t + (1 - lam)) lam x := by
      have h := ((hasDerivAt_id x).const_mul lam).add_const (1 - lam)
      simpa only [id_eq, mul_one] using h
    exact (hlin.log (ne_of_gt hu)).const_mul (q - 2)
  have h2 : HasDerivAt (fun t : ℝ => (p - 2) * Real.log t) ((p - 2) * x⁻¹) x :=
    (Real.hasDerivAt_log (ne_of_gt hx)).const_mul (p - 2)
  have hsub := h1.sub h2
  have heq : (q - 2) * (lam / (lam * x + (1 - lam))) - (p - 2) * x⁻¹ =
      ((q - p) * lam * x - (p - 2) * (1 - lam)) / (x * (lam * x + (1 - lam))) := by
    field_simp [ne_of_gt hx, ne_of_gt hu]
    ring
  rw [heq] at hsub
  exact hsub

/-- Exact sign factorization of `h'(x)` in terms of `ψ(x)`. -/
private lemma elH'_eq_exp_sub {lam p q c1 x : ℝ} (hne : lam ≠ 0) (hp : 1 < p) (hq : 1 < q)
    (hc1 : 0 < c1) (hx : 0 < x) (hu : 0 < lam * x + (1 - lam)) :
    elH' lam p q c1 x =
      lam ^ 2 * (q - 1) * x ^ (p - 2) *
        (Real.exp (Real.log (c1 * (p - 1) / (lam ^ 2 * (q - 1)))) -
          Real.exp (psiFun lam p q x)) := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hne
  have hfrac : 0 < c1 * (p - 1) / (lam ^ 2 * (q - 1)) := by positivity
  rw [Real.exp_log hfrac]
  have hexp_psi : Real.exp (psiFun lam p q x) =
      (lam * x + (1 - lam)) ^ (q - 2) / x ^ (p - 2) := by
    unfold psiFun
    rw [Real.exp_sub, Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hx]
    ring_nf
  rw [hexp_psi]
  unfold elH'
  have hxp : x ^ (p - 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx _)
  field_simp [ne_of_gt hlam2, show q - 1 ≠ 0 by linarith, hxp]

/-- A function whose values all lie in a set with at most 2 elements is two-valued. -/
private lemma isTwoValued_of_at_most_two_roots {m : ℕ} {P : ℝ → Prop}
    (h2 : ∀ x₁ x₂ x₃, P x₁ → P x₂ → P x₃ → x₁ < x₂ → x₂ < x₃ → False)
    (f : Fin m → ℝ) (hf : ∀ i, P (f i)) : IsTwoValued f := by
  classical
  let S : Finset ℝ := Finset.univ.image f
  have hcard : S.card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hcard1 : 1 < (S.erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
    have hcard2 : 0 < ((S.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard2
    have hba : b ≠ a := Finset.ne_of_mem_erase hb
    have hcb : c ≠ b := Finset.ne_of_mem_erase hc
    have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
    have hPa : P a := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha; exact hf i
    have hPb : P b := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hb); exact hf i
    have hPc : P c := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
      exact hf i
    rcases lt_or_gt_of_ne hba with hba' | hab'
    · rcases lt_or_gt_of_ne hcb with hcb' | hbc'
      · exact h2 c b a hPc hPb hPa hcb' hba'
      · rcases lt_or_gt_of_ne hca with hca' | hac'
        · exact h2 b c a hPb hPc hPa hbc' hca'
        · exact h2 b a c hPb hPa hPc hba' hac'
    · rcases lt_or_gt_of_ne hca with hca' | hac'
      · exact h2 c a b hPc hPa hPb hca' hab'
      · rcases lt_or_gt_of_ne hcb with hcb' | hbc'
        · exact h2 a c b hPa hPc hPb hac' hcb'
        · exact h2 a b c hPa hPb hPc hab' hbc'
  rcases eq_or_lt_of_le (Nat.zero_le S.card) with h0 | hpos
  · refine ⟨0, 0, fun i => ?_⟩
    exfalso
    have : f i ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ i)
    have := Finset.card_pos.mpr ⟨f i, this⟩
    omega
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    by_cases h1 : (S.erase a).Nonempty
    · obtain ⟨b, hb⟩ := h1
      have hsub : S ⊆ {a, b} := by
        intro x hx
        by_cases hxa : x = a
        · simp [hxa]
        · have hx' : x ∈ S.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
          have hcard' : (S.erase a).card = 1 := by
            have := Finset.card_erase_of_mem ha
            have := Finset.card_pos.mpr ⟨b, hb⟩
            omega
          have heq : S.erase a = {b} := Finset.card_eq_one.mp hcard' |>.elim fun z hz => by
            rw [hz] at hb ⊢; simp_all
          rw [heq] at hx'
          simp [Finset.mem_singleton.mp hx']
      refine ⟨a, b, fun i => ?_⟩
      have := hsub (Finset.mem_image_of_mem f (Finset.mem_univ i))
      simpa using this
    · rw [Finset.not_nonempty_iff_eq_empty] at h1
      refine ⟨a, a, fun i => ?_⟩
      left
      by_contra hne
      have : f i ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      rw [h1] at this
      exact Finset.notMem_empty _ this

/-- Root counting for `λ ∈ (0, 1)` and `1 < p ≤ 2`, `p < q`: at most two roots in `(0, ∞)`. -/
private lemma at_most_two_roots_pos_le_two {lam p q c1 c2 : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hp : 1 < p) (hp2 : p ≤ 2) (hpq : p < q)
    (hc1 : 0 < c1) {x₁ x₂ x₃ : ℝ} (hx₁ : 0 < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hr1 : elH lam p q c1 x₁ = c2) (hr2 : elH lam p q c1 x₂ = c2)
    (hr3 : elH lam p q c1 x₃ = c2) : False := by
  have hq : 1 < q := lt_trans hp hpq
  have hderiv_elH : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (elH lam p q c1) (elH' lam p q c1 t) t :=
    fun t ht => hasDerivAt_elH ht (by nlinarith [Set.mem_Ioi.mp ht])
  have hcont_elH : ContinuousOn (elH lam p q c1) (Set.Ioi 0) :=
    fun t ht => (hderiv_elH t ht).continuousAt.continuousWithinAt
  obtain ⟨u₁, hu₁, hdu₁⟩ := exists_hasDerivAt_eq_zero h12
    (hcont_elH.mono fun t ht => lt_of_lt_of_le hx₁ ht.1) (by rw [hr1, hr2])
    (fun t ht => hderiv_elH t (lt_trans hx₁ ht.1))
  obtain ⟨u₂, hu₂, hdu₂⟩ := exists_hasDerivAt_eq_zero h23
    (hcont_elH.mono fun t ht => lt_trans hx₁ (lt_of_lt_of_le h12 ht.1)) (by rw [hr2, hr3])
    (fun t ht => hderiv_elH t (lt_trans hx₁ (lt_trans h12 ht.1)))
  have hu₁_pos : 0 < u₁ := lt_trans hx₁ hu₁.1
  have hu₂_pos : 0 < u₂ := lt_trans hu₁_pos (lt_trans hu₁.2 hu₂.1)
  have hpsi_eq : psiFun lam p q u₁ = psiFun lam p q u₂ := by
    rw [elH'_eq_exp_sub (ne_of_gt hlam0) hp hq hc1 hu₁_pos (by nlinarith)] at hdu₁
    rw [elH'_eq_exp_sub (ne_of_gt hlam0) hp hq hc1 hu₂_pos (by nlinarith)] at hdu₂
    have hfac1 : 0 < lam ^ 2 * (q - 1) * u₁ ^ (p - 2) := by positivity
    have hfac2 : 0 < lam ^ 2 * (q - 1) * u₂ ^ (p - 2) := by positivity
    have he1 : Real.exp (psiFun lam p q u₁) =
        Real.exp (Real.log (c1 * (p - 1) / (lam ^ 2 * (q - 1)))) := by
      have := (mul_eq_zero.mp hdu₁).resolve_left (ne_of_gt hfac1); linarith
    have he2 : Real.exp (psiFun lam p q u₂) =
        Real.exp (Real.log (c1 * (p - 1) / (lam ^ 2 * (q - 1)))) := by
      have := (mul_eq_zero.mp hdu₂).resolve_left (ne_of_gt hfac2); linarith
    exact Real.exp_injective (he1.trans he2.symm)
  -- `ψ` is strictly increasing on `(0, ∞)`
  have hpsi_strict : StrictMonoOn (psiFun lam p q) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · exact fun t ht => (hasDerivAt_psiFun ht (by nlinarith [Set.mem_Ioi.mp ht])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hasDerivAt_psiFun ht (by nlinarith [Set.mem_Ioi.mp ht])).deriv]
      have hnum : 0 < (q - p) * lam * t - (p - 2) * (1 - lam) := by
        have ht0 : 0 < t := ht
        have h1 : 0 < (q - p) * lam * t := mul_pos (mul_pos (by linarith) hlam0) ht0
        have h2 : (p - 2) * (1 - lam) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        linarith
      have hden : 0 < t * (lam * t + (1 - lam)) := by
        have ht0 : 0 < t := ht
        exact mul_pos ht0 (by nlinarith)
      exact div_pos hnum hden
  have hlt := hpsi_strict hu₁_pos hu₂_pos (lt_trans hu₁.2 hu₂.1)
  linarith

/-- Root counting for `λ ∈ (0, 1)` and `2 < p < q`: at most two roots in `(0, ∞)` when `c₂ > 0`. -/
private lemma at_most_two_roots_pos_gt_two {lam p q c1 c2 : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hp2 : 2 < p) (hpq : p < q)
    (hc1 : 0 < c1) (hc2 : 0 < c2) {x₁ x₂ x₃ : ℝ} (hx₁ : 0 < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hr1 : elH lam p q c1 x₁ = c2) (hr2 : elH lam p q c1 x₂ = c2)
    (hr3 : elH lam p q c1 x₃ = c2) : False := by
  have hp : 1 < p := by linarith
  have hq : 1 < q := lt_trans hp hpq
  have hderiv_elH : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (elH lam p q c1) (elH' lam p q c1 t) t :=
    fun t ht => hasDerivAt_elH ht (by nlinarith [Set.mem_Ioi.mp ht])
  have hcont_elH : ContinuousOn (elH lam p q c1) (Set.Ici 0) := by
    unfold elH
    refine (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by linarith))).continuousOn.sub ?_
    exact (continuous_const.mul (((continuous_const.mul continuous_id).add continuous_const).rpow_const
      fun _ => Or.inr (by linarith))).continuousOn
  -- MVT on `[0, x₁]`: `h(0) < 0 < c₂ = h(x₁)` gives `v₀ ∈ (0, x₁)` with `h'(v₀) > 0`
  obtain ⟨v₀, hv₀, hdv₀⟩ := exists_hasDerivAt_eq_slope (elH lam p q c1) (elH' lam p q c1) hx₁
    (hcont_elH.mono fun t ht => ht.1) (fun t ht => hderiv_elH t ht.1)
  have hh0 : elH lam p q c1 0 < 0 := by
    unfold elH
    rw [Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero, mul_zero, zero_add, zero_sub]
    exact neg_lt_zero.mpr (mul_pos hlam0 (Real.rpow_pos_of_pos (by linarith) _))
  have hdv₀_pos : 0 < elH' lam p q c1 v₀ := by
    rw [hdv₀, hr1, sub_zero]
    exact div_pos (by linarith) hx₁
  -- Rolle on `[x₁, x₂]` and `[x₂, x₃]` gives `u₁ ∈ (x₁, x₂)` and `u₂ ∈ (x₂, x₃)` with `h'(u₁) = h'(u₂) = 0`
  obtain ⟨u₁, hu₁, hdu₁⟩ := exists_hasDerivAt_eq_zero h12
    (hcont_elH.mono fun t ht => le_of_lt (lt_of_lt_of_le hx₁ ht.1)) (by rw [hr1, hr2])
    (fun t ht => hderiv_elH t (lt_trans hx₁ ht.1))
  obtain ⟨u₂, hu₂, hdu₂⟩ := exists_hasDerivAt_eq_zero h23
    (hcont_elH.mono fun t ht => le_of_lt (lt_trans hx₁ (lt_of_lt_of_le h12 ht.1))) (by rw [hr2, hr3])
    (fun t ht => hderiv_elH t (lt_trans hx₁ (lt_trans h12 ht.1)))
  set K := Real.log (c1 * (p - 1) / (lam ^ 2 * (q - 1)))
  have hv₀_pos : 0 < v₀ := hv₀.1
  have hu₁_pos : 0 < u₁ := lt_trans hx₁ hu₁.1
  have hu₂_pos : 0 < u₂ := lt_trans hu₁_pos (lt_trans hu₁.2 hu₂.1)
  have hpsi_v₀ : psiFun lam p q v₀ < K := by
    rw [elH'_eq_exp_sub (ne_of_gt hlam0) hp hq hc1 hv₀_pos (by nlinarith)] at hdv₀_pos
    have hfac : 0 < lam ^ 2 * (q - 1) * v₀ ^ (p - 2) := by positivity
    have hsub : 0 < Real.exp K - Real.exp (psiFun lam p q v₀) := pos_of_mul_pos_right hdv₀_pos (le_of_lt hfac)
    exact Real.exp_lt_exp.mp (by linarith)
  have hpsi_u₁ : psiFun lam p q u₁ = K := by
    rw [elH'_eq_exp_sub (ne_of_gt hlam0) hp hq hc1 hu₁_pos (by nlinarith)] at hdu₁
    have hfac : 0 < lam ^ 2 * (q - 1) * u₁ ^ (p - 2) := by positivity
    have hsub := (mul_eq_zero.mp hdu₁).resolve_left (ne_of_gt hfac)
    exact Real.exp_injective (by linarith)
  have hpsi_u₂ : psiFun lam p q u₂ = K := by
    rw [elH'_eq_exp_sub (ne_of_gt hlam0) hp hq hc1 hu₂_pos (by nlinarith)] at hdu₂
    have hfac : 0 < lam ^ 2 * (q - 1) * u₂ ^ (p - 2) := by positivity
    have hsub := (mul_eq_zero.mp hdu₂).resolve_left (ne_of_gt hfac)
    exact Real.exp_injective (by linarith)
  -- `ψ` is strictly decreasing on `(0, x₀]` and strictly increasing on `[x₀, ∞)`
  set x₀ := (p - 2) * (1 - lam) / ((q - p) * lam)
  have hx₀_pos : 0 < x₀ := div_pos (by nlinarith) (by nlinarith)
  have hpsi_anti : StrictAntiOn (psiFun lam p q) (Set.Ioc 0 x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 x₀) ?_ ?_
    · exact fun t ht => (hasDerivAt_psiFun ht.1 (by nlinarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hasDerivAt_psiFun ht.1 (by nlinarith [ht.1])).deriv]
      have hnum : (q - p) * lam * t - (p - 2) * (1 - lam) < 0 := by
        have hmul : (q - p) * lam * t < (q - p) * lam * x₀ :=
          mul_lt_mul_of_pos_left ht.2 (by nlinarith)
        have hx0_mul : (q - p) * lam * x₀ = (p - 2) * (1 - lam) := by
          dsimp only [x₀]; field_simp [show (q - p) * lam ≠ 0 by nlinarith]
        linarith
      exact div_neg_of_neg_of_pos hnum (mul_pos ht.1 (by nlinarith [ht.1]))
  have hpsi_mono : StrictMonoOn (psiFun lam p q) (Set.Ici x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x₀) ?_ ?_
    · exact fun t ht => (hasDerivAt_psiFun (lt_of_lt_of_le hx₀_pos ht)
        (by nlinarith [lt_of_lt_of_le hx₀_pos ht])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have htpos : 0 < t := lt_trans hx₀_pos ht
      rw [(hasDerivAt_psiFun htpos (by nlinarith)).deriv]
      have hnum : 0 < (q - p) * lam * t - (p - 2) * (1 - lam) := by
        have hmul : (q - p) * lam * x₀ < (q - p) * lam * t :=
          mul_lt_mul_of_pos_left ht (by nlinarith)
        have hx0_mul : (q - p) * lam * x₀ = (p - 2) * (1 - lam) := by
          dsimp only [x₀]; field_simp [show (q - p) * lam ≠ 0 by nlinarith]
        linarith
      exact div_pos hnum (mul_pos htpos (by nlinarith))
  rcases le_or_gt x₀ u₁ with hx₀u₁ | hu₁x₀
  · have hlt := hpsi_mono hx₀u₁ (le_of_lt (lt_of_le_of_lt hx₀u₁ (lt_trans hu₁.2 hu₂.1)))
      (lt_trans hu₁.2 hu₂.1)
    linarith
  · have hv₀_lt_u₁ : v₀ < u₁ := lt_trans hv₀.2 hu₁.1
    have hgt := hpsi_anti ⟨hv₀_pos, le_of_lt (lt_trans hv₀_lt_u₁ hu₁x₀)⟩
      ⟨hu₁_pos, le_of_lt hu₁x₀⟩ hv₀_lt_u₁
    linarith

/-- Root counting for `λ < 0` and `2 ≤ p < q`: at most two roots in `(0, (1 - λ) / (-λ))`. -/
private lemma at_most_two_roots_neg_ge_two {lam p q c1 c2 : ℝ}
    (hlam_neg : lam < 0) (hp2 : 2 ≤ p) (hpq : p < q) (hc1 : 0 < c1)
    {x₁ x₂ x₃ : ℝ} (hx₁ : 0 < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hu₃ : 0 < lam * x₃ + (1 - lam))
    (hr1 : elH lam p q c1 x₁ = c2) (hr2 : elH lam p q c1 x₂ = c2)
    (hr3 : elH lam p q c1 x₃ = c2) : False := by
  have hp : 1 < p := by linarith
  have hq : 1 < q := lt_trans hp hpq
  have hu_of_le : ∀ t, t ≤ x₃ → 0 < lam * t + (1 - lam) := fun t ht => by nlinarith
  have hderiv_elH : ∀ t ∈ Set.Ioo 0 x₃, HasDerivAt (elH lam p q c1) (elH' lam p q c1 t) t :=
    fun t ht => hasDerivAt_elH ht.1 (hu_of_le t (le_of_lt ht.2))
  have hcont_elH : ContinuousOn (elH lam p q c1) (Set.Ioc 0 x₃) :=
    fun t ht => (hasDerivAt_elH ht.1 (hu_of_le t ht.2)).continuousAt.continuousWithinAt
  obtain ⟨u₁, hu₁, hdu₁⟩ := exists_hasDerivAt_eq_zero h12
    (hcont_elH.mono fun t ht => ⟨lt_of_lt_of_le hx₁ ht.1, le_of_lt (lt_of_le_of_lt ht.2 h23)⟩)
    (by rw [hr1, hr2])
    (fun t ht => hderiv_elH t ⟨lt_trans hx₁ ht.1, lt_trans ht.2 h23⟩)
  obtain ⟨u₂, hu₂, hdu₂⟩ := exists_hasDerivAt_eq_zero h23
    (hcont_elH.mono fun t ht => ⟨lt_trans hx₁ (lt_of_lt_of_le h12 ht.1), ht.2⟩)
    (by rw [hr2, hr3])
    (fun t ht => hderiv_elH t ⟨lt_trans hx₁ (lt_trans h12 ht.1), ht.2⟩)
  have hu₁_pos : 0 < u₁ := lt_trans hx₁ hu₁.1
  have hu₂_pos : 0 < u₂ := lt_trans hu₁_pos (lt_trans hu₁.2 hu₂.1)
  have hpsi_eq : psiFun lam p q u₁ = psiFun lam p q u₂ := by
    rw [elH'_eq_exp_sub (ne_of_lt hlam_neg) hp hq hc1 hu₁_pos (hu_of_le u₁ (le_of_lt (lt_trans hu₁.2 h23)))] at hdu₁
    rw [elH'_eq_exp_sub (ne_of_lt hlam_neg) hp hq hc1 hu₂_pos (hu_of_le u₂ (le_of_lt hu₂.2))] at hdu₂
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero (ne_of_lt hlam_neg)
    have hfac1 : 0 < lam ^ 2 * (q - 1) * u₁ ^ (p - 2) := by positivity
    have hfac2 : 0 < lam ^ 2 * (q - 1) * u₂ ^ (p - 2) := by positivity
    have he1 : Real.exp (psiFun lam p q u₁) =
        Real.exp (Real.log (c1 * (p - 1) / (lam ^ 2 * (q - 1)))) := by
      have := (mul_eq_zero.mp hdu₁).resolve_left (ne_of_gt hfac1); linarith
    have he2 : Real.exp (psiFun lam p q u₂) =
        Real.exp (Real.log (c1 * (p - 1) / (lam ^ 2 * (q - 1)))) := by
      have := (mul_eq_zero.mp hdu₂).resolve_left (ne_of_gt hfac2); linarith
    exact Real.exp_injective (he1.trans he2.symm)
  -- `ψ` is strictly decreasing on `(0, x₃]`
  have hpsi_anti : StrictAntiOn (psiFun lam p q) (Set.Ioc 0 x₃) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 x₃) ?_ ?_
    · exact fun t ht => (hasDerivAt_psiFun ht.1 (hu_of_le t ht.2)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hasDerivAt_psiFun ht.1 (hu_of_le t (le_of_lt ht.2))).deriv]
      have hnum : (q - p) * lam * t - (p - 2) * (1 - lam) < 0 := by
        have h1 : (q - p) * lam * t < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hlam_neg) ht.1
        have h2 : 0 ≤ (p - 2) * (1 - lam) := mul_nonneg (by linarith) (by linarith)
        linarith
      exact div_neg_of_neg_of_pos hnum (mul_pos ht.1 (hu_of_le t (le_of_lt ht.2)))
  have hgt := hpsi_anti ⟨hu₁_pos, le_of_lt (lt_trans hu₁.2 h23)⟩ ⟨hu₂_pos, le_of_lt hu₂.2⟩
    (lt_trans hu₁.2 hu₂.1)
  linarith

/-- Theorem 2(i): Positive correlation `λ ∈ (0, 1)`, all `1 < p < q`. -/
private lemma opnorm_le_one_pos_corr {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hp : 1 < p) (hpq : p < q)
    (h2v : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → IsTwoValued f → normR q (Tlam lam f) ≤ normR p f) :
    ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → normR q (Tlam lam f) ≤ normR p f := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hq : 1 < q := lt_trans hp hpq
  have hlo : -(1 / ((m : ℝ) - 1)) ≤ lam := by
    have : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
    have : 0 < 1 / ((m : ℝ) - 1) := by positivity
    linarith
  obtain ⟨fstar, hfstar_mem, hfstar_max⟩ := exists_max_Phi hm0 lam hp hq
  obtain ⟨hA_pos, hB_ge1, hC_ge1, hf_pos, _, hEL⟩ :=
    euler_lagrange_of_maximizer hm hlo hlam1 (ne_of_gt hlam0) hp hpq hfstar_mem hfstar_max
  set A := meanPow (q - 1) (Tlam lam fstar)
  set B := meanPow q (Tlam lam fstar)
  set C := meanPow p fstar
  have hc1 : 0 < B / C := div_pos (by linarith) (by linarith)
  have hc2 : 0 < (1 - lam) * A := mul_pos (by linarith) hA_pos
  have hfstar_2v : IsTwoValued fstar := by
    refine isTwoValued_of_at_most_two_roots
      (P := fun x => 0 < x ∧ elH lam p q (B / C) x = (1 - lam) * A) ?_ fstar
      (fun i => ⟨hf_pos i, hEL i⟩)
    intro x₁ x₂ x₃ h1 h2 h3 h12 h23
    rcases le_or_gt p 2 with hp2 | hp2
    · exact at_most_two_roots_pos_le_two hlam0 hlam1 hp hp2 hpq hc1 h1.1 h12 h23 h1.2 h2.2 h3.2
    · exact at_most_two_roots_pos_gt_two hlam0 hlam1 hp2 hpq hc1 hc2 h1.1 h12 h23 h1.2 h2.2 h3.2
  have hle1 : Phi lam p q fstar ≤ 1 := by
    unfold Phi
    have hden : 0 < normR p fstar := lt_of_lt_of_le (zero_lt_one (α := ℝ))
      (by rw [← hfstar_mem.2]; exact avg_le_normR hm0 (le_of_lt hp) hfstar_mem.1)
    exact (div_le_one hden).mpr (h2v fstar hfstar_mem.1 hfstar_2v)
  exact opnorm_le_one_of_max_le_one hm2 hlo (le_of_lt hlam1) hp hq hfstar_max hle1

/-- Theorem 2(ii): Negative correlation `λ ∈ [-1/(m-1), 0)` with `2 ≤ p < q`. -/
private lemma opnorm_le_one_neg_ge_two {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hlam_neg : lam < 0) (hp2 : 2 ≤ p) (hpq : p < q)
    (h2v : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → IsTwoValued f → normR q (Tlam lam f) ≤ normR p f) :
    ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → normR q (Tlam lam f) ≤ normR p f := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hp : 1 < p := by linarith
  have hq : 1 < q := lt_trans hp hpq
  obtain ⟨fstar, hfstar_mem, hfstar_max⟩ := exists_max_Phi hm0 lam hp hq
  obtain ⟨_, hB_ge1, hC_ge1, hf_pos, hTf_pos, hEL⟩ :=
    euler_lagrange_of_maximizer hm hlo (by linarith) (ne_of_lt hlam_neg) hp hpq hfstar_mem hfstar_max
  set A := meanPow (q - 1) (Tlam lam fstar)
  set B := meanPow q (Tlam lam fstar)
  set C := meanPow p fstar
  have hc1 : 0 < B / C := div_pos (by linarith) (by linarith)
  have hfstar_2v : IsTwoValued fstar := by
    refine isTwoValued_of_at_most_two_roots
      (P := fun x => 0 < x ∧ 0 < lam * x + (1 - lam) ∧ elH lam p q (B / C) x = (1 - lam) * A)
      ?_ fstar (fun i => ⟨hf_pos i, by have := hTf_pos i; unfold Tlam at this; rwa [hfstar_mem.2, mul_one] at this, hEL i⟩)
    intro x₁ x₂ x₃ h1 h2 h3 h12 h23
    exact at_most_two_roots_neg_ge_two hlam_neg hp2 hpq hc1 h1.1 h12 h23 h3.2.1 h1.2.2 h2.2.2 h3.2.2
  have hle1 : Phi lam p q fstar ≤ 1 := by
    unfold Phi
    have hden : 0 < normR p fstar := lt_of_lt_of_le (zero_lt_one (α := ℝ))
      (by rw [← hfstar_mem.2]; exact avg_le_normR hm0 (le_of_lt hp) hfstar_mem.1)
    exact (div_le_one hden).mpr (h2v fstar hfstar_mem.1 hfstar_2v)
  exact opnorm_le_one_of_max_le_one hm2 hlo (by linarith) hp hq hfstar_max hle1

/-- Theorem 2(iii): Negative correlation `λ ∈ [-1/(m-1), 0)` with `1 < p < q ≤ 2` via duality. -/
private lemma opnorm_le_one_neg_le_two {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hlam_neg : lam < 0) (hp : 1 < p) (hpq : p < q) (hq2 : q ≤ 2)
    (h2v_dual : ∀ g : Fin m → ℝ, (∀ i, 0 ≤ g i) → IsTwoValued g →
      normR (conjExp p) (Tlam lam g) ≤ normR (conjExp q) g) :
    ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → normR q (Tlam lam f) ≤ normR p f := by
  have hm2 : 2 ≤ m := by omega
  have hq'ge2 : 2 ≤ conjExp q := by
    unfold conjExp
    rw [le_div_iff₀ (by linarith : 0 < q - 1)]
    linarith
  have hq'ltp' : conjExp q < conjExp p := conjExp_lt_conjExp hp hpq
  have hdual := opnorm_le_one_neg_ge_two hm hlo hlam_neg hq'ge2 hq'ltp' h2v_dual
  exact primal_of_dual hm2 hlo (by linarith) hp (le_of_lt hpq) hdual

/-! ### Section 6: Universal Self-Dual Hypercontractivity (Theorem 4) -/

/-- **Theorem 4 (Universal Self-Dual Hypercontractivity):**
    For every `m ≥ 3` and `μ ∈ (0, 1 / (m - 1)]`, `‖T_{-μ} f‖_{1 + 1/μ} ≤ ‖f‖_{1 + μ}`
    holds unconditionally for all `f ≥ 0`. -/
private lemma opnorm_selfdual {m : ℕ} (hm : 3 ≤ m) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1)) :
    ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) →
      normR (1 + 1 / μ) (Tlam (-μ) f) ≤ normR (1 + μ) f := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hμ_half : μ ≤ 1 / 2 := le_trans hμ1 (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hμ_lt1 : μ < 1 := by linarith
  set p₀ : ℝ := 1 + μ
  set q₀ : ℝ := 1 + 1 / μ
  have hp₀ : 1 < p₀ := by dsimp only [p₀]; linarith
  have hp₀q₀ : p₀ < q₀ := by
    dsimp only [p₀, q₀]
    have : μ < 1 / μ := by rw [lt_div_iff₀ hμ0]; nlinarith
    linarith
  have hq₀ : 1 < q₀ := lt_trans hp₀ hp₀q₀
  have hlo : -(1 / ((m : ℝ) - 1)) ≤ -μ := by linarith
  obtain ⟨fstar, hfstar_mem, hfstar_max⟩ := exists_max_Phi hm0 (-μ) hp₀ hq₀
  have hle1 : Phi (-μ) p₀ q₀ fstar ≤ 1 := by
    by_contra hgt1
    push Not at hgt1
    obtain ⟨_, hB_ge1, hC_ge1, hf_pos, hTf_pos, hEL⟩ :=
      euler_lagrange_of_maximizer hm hlo (by linarith) (by linarith) hp₀ hp₀q₀ hfstar_mem hfstar_max
    set A := meanPow (q₀ - 1) (Tlam (-μ) fstar)
    set B := meanPow q₀ (Tlam (-μ) fstar)
    set C := meanPow p₀ fstar
    have hB_pos : 0 < B := by linarith
    have hC_pos : 0 < C := by linarith
    -- Show `c₁ = B / C > 1`
    have hc1_gt1 : 1 < B / C := by
      have hM : 1 < B ^ (1 / q₀) / C ^ (1 / p₀) := hgt1
      have hCpow : 0 < C ^ (1 / p₀) := Real.rpow_pos_of_pos hC_pos _
      have hBgt : C ^ (1 / p₀) < B ^ (1 / q₀) := (one_lt_div hCpow).mp hM
      have hpow := Real.rpow_lt_rpow (le_of_lt hCpow) hBgt (by linarith : 0 < q₀)
      rw [← Real.rpow_mul (le_of_lt hC_pos), ← Real.rpow_mul (le_of_lt hB_pos),
        one_div_mul_cancel (by linarith : q₀ ≠ 0), Real.rpow_one] at hpow
      have hC_lt_Cp : C ≤ C ^ (1 / p₀ * q₀) := by
        have hexp : 1 ≤ 1 / p₀ * q₀ := by
          rw [one_div_mul_eq_div, one_le_div (by linarith)]; linarith
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC_ge1 hexp
      exact (one_lt_div hC_pos).mpr (lt_of_le_of_lt hC_lt_Cp hpow)
    -- Show `elH' (-μ) p₀ q₀ (B / C) x > 0` for all `x ∈ (0, (1 + μ) / μ)` by weighted AM–GM
    have hderiv_pos : ∀ x : ℝ, 0 < x → 0 < 1 + μ - μ * x → 0 < elH' (-μ) p₀ q₀ (B / C) x := by
      intro x hx hu
      have hw1 : 0 < μ / (1 + μ) := div_pos hμ0 (by linarith)
      have hw2 : 0 < 1 / (1 + μ) := div_pos zero_lt_one (by linarith)
      have hwsum : μ / (1 + μ) + 1 / (1 + μ) = 1 := by
        field_simp [show 1 + μ ≠ 0 by linarith]; ring
      have ham := Real.geom_mean_le_arith_mean2_weighted
        (le_of_lt hw1) (le_of_lt hw2) (le_of_lt hx) (le_of_lt hu) hwsum
      have harith : μ / (1 + μ) * x + 1 / (1 + μ) * (1 + μ - μ * x) = 1 := by
        field_simp [show 1 + μ ≠ 0 by linarith]; ring
      rw [harith] at ham
      have hexp_pos : 0 < (1 - μ ^ 2) / μ := div_pos (by nlinarith) hμ0
      have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _)
        (Real.rpow_nonneg (le_of_lt hu) _)) ham (le_of_lt hexp_pos)
      rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg (le_of_lt hx) _)
        (Real.rpow_nonneg (le_of_lt hu) _), ← Real.rpow_mul (le_of_lt hx),
        ← Real.rpow_mul (le_of_lt hu)] at hpow
      have he1 : μ / (1 + μ) * ((1 - μ ^ 2) / μ) = 1 - μ := by
        field_simp [ne_of_gt hμ0, show 1 + μ ≠ 0 by linarith]; ring
      have he2 : 1 / (1 + μ) * ((1 - μ ^ 2) / μ) = (1 - μ) / μ := by
        field_simp [ne_of_gt hμ0, show 1 + μ ≠ 0 by linarith]; ring
      rw [he1, he2] at hpow
      -- Factor `elH'`
      have hident : elH' (-μ) p₀ q₀ (B / C) x =
          μ * x ^ (μ - 1) * (B / C - x ^ (1 - μ) * (1 + μ - μ * x) ^ ((1 - μ) / μ)) := by
        unfold elH'
        have hp1 : p₀ - 1 = μ := by dsimp only [p₀]; ring
        have hp2 : p₀ - 2 = μ - 1 := by dsimp only [p₀]; ring
        have hq1 : q₀ - 1 = 1 / μ := by dsimp only [q₀]; ring
        have hq2 : q₀ - 2 = (1 - μ) / μ := by
          dsimp only [q₀]; field_simp [ne_of_gt hμ0]; ring
        have hlin : -μ * x + (1 - -μ) = 1 + μ - μ * x := by ring
        rw [hp1, hp2, hq1, hq2, hlin]
        have hxmul : x ^ (μ - 1) * x ^ (1 - μ) = 1 := by
          rw [← Real.rpow_add hx]; simp
        have hμsq : (-μ) ^ 2 * (1 / μ) = μ := by field_simp [ne_of_gt hμ0]
        rw [hμsq, mul_sub]
        have hterm2 : μ * x ^ (μ - 1) * (x ^ (1 - μ) * (1 + μ - μ * x) ^ ((1 - μ) / μ)) =
            μ * (1 + μ - μ * x) ^ ((1 - μ) / μ) := by
          calc μ * x ^ (μ - 1) * (x ^ (1 - μ) * (1 + μ - μ * x) ^ ((1 - μ) / μ))
              = μ * (x ^ (μ - 1) * x ^ (1 - μ)) * (1 + μ - μ * x) ^ ((1 - μ) / μ) := by ring
            _ = μ * 1 * (1 + μ - μ * x) ^ ((1 - μ) / μ) := by rw [hxmul]
            _ = μ * (1 + μ - μ * x) ^ ((1 - μ) / μ) := by ring
        rw [hterm2]; ring
      rw [hident]
      exact mul_pos (mul_pos hμ0 (Real.rpow_pos_of_pos hx _)) (by linarith)
    -- Strict monotonicity of `elH` forces `fstar` to be constant `= 1`
    have hstrict : StrictMonoOn (elH (-μ) p₀ q₀ (B / C)) (Set.Ioo 0 ((1 + μ) / μ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo 0 ((1 + μ) / μ)) ?_ ?_
      · intro x hx
        have hu : 0 < -μ * x + (1 - -μ) := by
          have : x < (1 + μ) / μ := hx.2
          rw [lt_div_iff₀ hμ0] at this; linarith
        exact (hasDerivAt_elH hx.1 hu).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioo] at hx
        have hu : 0 < 1 + μ - μ * x := by
          have : x < (1 + μ) / μ := hx.2
          rw [lt_div_iff₀ hμ0] at this; linarith
        have hu' : 0 < -μ * x + (1 - -μ) := by linarith
        rw [(hasDerivAt_elH hx.1 hu').deriv]
        exact hderiv_pos x hx.1 hu
    have hf_in_Ioo : ∀ i, fstar i ∈ Set.Ioo 0 ((1 + μ) / μ) := by
      intro i
      refine ⟨hf_pos i, ?_⟩
      have hTi := hTf_pos i
      unfold Tlam at hTi; rw [hfstar_mem.2, mul_one] at hTi
      rw [lt_div_iff₀ hμ0]; linarith
    have hf_const : ∀ i j, fstar i = fstar j := by
      intro i j
      exact hstrict.injOn (hf_in_Ioo i) (hf_in_Ioo j) ((hEL i).trans (hEL j).symm)
    have hf_eq1 : fstar = fun _ => 1 := by
      have i0 : Fin m := ⟨0, hm0⟩
      have havg : avg fstar = fstar i0 := by
        have : fstar = fun _ => fstar i0 := by ext j; exact hf_const j i0
        rw [this, avg_const hm0]
      ext j
      rw [hf_const j i0, ← havg, hfstar_mem.2]
    have hphi1 : Phi (-μ) p₀ q₀ fstar = 1 := by
      rw [hf_eq1]
      unfold Phi
      have hT1 : Tlam (-μ) (fun _ : Fin m => (1 : ℝ)) = fun _ => 1 := by
        ext y; unfold Tlam; rw [avg_const hm0]; ring
      rw [hT1, normR_const hm0 (by linarith) zero_le_one, normR_const hm0 (by linarith) zero_le_one,
        div_one]
    linarith
  exact opnorm_le_one_of_max_le_one hm2 hlo (by linarith) hp₀ hq₀ hfstar_max hle1

/-- Corollary of Theorem 4: unconditional hypercontractivity on the rectangle
    `p ≥ 1 + μ`, `q ≤ 1 + 1 / μ`. -/
private lemma opnorm_selfdual_rect {m : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1))
    (hp_ge : 1 + μ ≤ p) (hq_le : q ≤ 1 + 1 / μ) (hq_pos : 0 < q) :
    ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → normR q (Tlam (-μ) f) ≤ normR p f := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  intro f hf
  calc normR q (Tlam (-μ) f)
      ≤ normR (1 + 1 / μ) (Tlam (-μ) f) :=
        normR_mono hm0 hq_pos hq_le (Tlam_nonneg hm2 (by linarith) (by linarith) hf)
    _ ≤ normR (1 + μ) f := opnorm_selfdual hm hμ0 hμ1 f hf
    _ ≤ normR p f := normR_mono hm0 (by linarith) hp_ge hf

/-! ### Section 7: Negative-Correlation Lower Corner (`1 < p < 1 + μ`, `2 < q`) -/

/-- **Lemma 7.1 (Spectral necessity from the `k = m - 1` two-valued partition):**
    If `‖T_{-μ} f‖_q ≤ ‖f‖_p` holds for all two-valued `f ≥ 0`, then `(q - 1) μ² ≤ p - 1`. -/
private lemma spectral_bound_of_twoValued {m : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1)) (hp : 1 < p) (hpq : p < q)
    (h2v : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → IsTwoValued f → normR q (Tlam (-μ) f) ≤ normR p f) :
    (q - 1) * μ ^ 2 ≤ p - 1 := by
  have hm0 : 0 < m := by omega
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hq : 1 < q := lt_trans hp hpq
  have hμm1 : μ * ((m : ℝ) - 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hμ1 (le_of_lt hm1pos)
    rwa [one_div_mul_cancel (ne_of_gt hm1pos)] at this
  set w₀ : ℝ := ((m : ℝ) - 1) / (m : ℝ)
  have hw₀_sum : w₀ + 1 / (m : ℝ) = 1 := by
    dsimp only [w₀]; field_simp [ne_of_gt hmpos]; ring
  let Aq : ℝ → ℝ := fun ε => w₀ * (1 + μ * ε) ^ q + (1 / (m : ℝ)) * (1 - μ * ((m : ℝ) - 1) * ε) ^ q
  let Ap : ℝ → ℝ := fun ε => w₀ * (1 - ε) ^ p + (1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * ε) ^ p
  let Aq' : ℝ → ℝ := fun ε =>
    q * μ * w₀ * ((1 + μ * ε) ^ (q - 1) - (1 - μ * ((m : ℝ) - 1) * ε) ^ (q - 1))
  let Ap' : ℝ → ℝ := fun ε =>
    p * w₀ * ((1 + ((m : ℝ) - 1) * ε) ^ (p - 1) - (1 - ε) ^ (p - 1))
  let U : ℝ → ℝ := fun ε => (1 / q) * Real.log (Aq ε) - (1 / p) * Real.log (Ap ε)
  let U' : ℝ → ℝ := fun ε => (1 / q) * (Aq' ε / Aq ε) - (1 / p) * (Ap' ε / Ap ε)
  -- `U(ε) ≤ 0` for all `ε ∈ [0, 1/2]`
  have hU_nonpos : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 → U ε ≤ 0 := by
    intro ε hε0 hε1
    let i0 : Fin m := ⟨0, hm0⟩
    let f : Fin m → ℝ := fun i => if i = i0 then 1 + ((m : ℝ) - 1) * ε else 1 - ε
    have hf_nn : ∀ i, 0 ≤ f i := fun i => by dsimp only [f]; split_ifs <;> nlinarith
    have hf_2v : IsTwoValued f := ⟨1 + ((m : ℝ) - 1) * ε, 1 - ε, fun i => by dsimp only [f]; split_ifs <;> simp⟩
    have hf_avg : avg f = 1 := by
      unfold avg f
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      simp only [↓reduceIte]
      have hrest : ∑ i ∈ Finset.univ.erase i0, (if i = i0 then 1 + ((m : ℝ) - 1) * ε else 1 - ε) =
          ((m : ℝ) - 1) * (1 - ε) := by
        have hcongr : ∑ i ∈ Finset.univ.erase i0, (if i = i0 then 1 + ((m : ℝ) - 1) * ε else 1 - ε) =
            ∑ _i ∈ Finset.univ.erase i0, (1 - ε) :=
          Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hrest]; field_simp [ne_of_gt hmpos]; ring
    have hTf_eq : ∀ i, Tlam (-μ) f i =
        if i = i0 then 1 - μ * ((m : ℝ) - 1) * ε else 1 + μ * ε := by
      intro i; unfold Tlam; rw [hf_avg]; dsimp only [f]; split_ifs <;> ring
    have hmp_p : meanPow p f = Ap ε := by
      unfold meanPow Ap
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hrest : ∑ i ∈ Finset.univ.erase i0, (f i) ^ p = ((m : ℝ) - 1) * (1 - ε) ^ p := by
        have hcongr : ∑ i ∈ Finset.univ.erase i0, (f i) ^ p =
            ∑ _i ∈ Finset.univ.erase i0, (1 - ε) ^ p :=
          Finset.sum_congr rfl fun i hi => by dsimp only [f]; simp [Finset.ne_of_mem_erase hi]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hrest]
      have hi0 : f i0 = 1 + ((m : ℝ) - 1) * ε := by simp [f]
      rw [hi0]; dsimp only [w₀]; field_simp [ne_of_gt hmpos]; ring
    have hmp_q : meanPow q (Tlam (-μ) f) = Aq ε := by
      unfold meanPow Aq
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hrest : ∑ i ∈ Finset.univ.erase i0, (Tlam (-μ) f i) ^ q = ((m : ℝ) - 1) * (1 + μ * ε) ^ q := by
        have hcongr : ∑ i ∈ Finset.univ.erase i0, (Tlam (-μ) f i) ^ q =
            ∑ _i ∈ Finset.univ.erase i0, (1 + μ * ε) ^ q :=
          Finset.sum_congr rfl fun i hi => by rw [hTf_eq i]; simp [Finset.ne_of_mem_erase hi]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hrest, hTf_eq i0]; simp only [↓reduceIte]; dsimp only [w₀]; field_simp [ne_of_gt hmpos]; ring
    have hle := h2v f hf_nn hf_2v
    unfold normR at hle
    rw [hmp_q, hmp_p] at hle
    have hAq_pos : 0 < Aq ε := by
      dsimp only [Aq]
      have h1 : 0 < w₀ * (1 + μ * ε) ^ q := mul_pos (by dsimp only [w₀]; positivity)
        (Real.rpow_pos_of_pos (by nlinarith) _)
      have h2 : 0 ≤ (1 / (m : ℝ)) * (1 - μ * ((m : ℝ) - 1) * ε) ^ q :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith) _)
      linarith
    have hAp_pos : 0 < Ap ε := by
      dsimp only [Ap]
      have h1 : 0 < w₀ * (1 - ε) ^ p := mul_pos (by dsimp only [w₀]; positivity)
        (Real.rpow_pos_of_pos (by linarith) _)
      have h2 : 0 ≤ (1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * ε) ^ p :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith) _)
      linarith
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hAq_pos _) hle
    rw [Real.log_rpow hAq_pos, Real.log_rpow hAp_pos] at hlog
    dsimp only [U]; linarith
  -- Positivity & derivatives of `Aq`, `Ap`, `U` on `[0, 1/2]`
  have hAq_pos_on : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < Aq t := fun t ht => by
    dsimp only [Aq]
    have h1 : 0 < w₀ * (1 + μ * t) ^ q := mul_pos (by dsimp only [w₀]; positivity)
      (Real.rpow_pos_of_pos (by nlinarith [ht.1]) _)
    have h2 : 0 ≤ (1 / (m : ℝ)) * (1 - μ * ((m : ℝ) - 1) * t) ^ q :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
    linarith
  have hAp_pos_on : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < Ap t := fun t ht => by
    dsimp only [Ap]
    have h1 : 0 < w₀ * (1 - t) ^ p := mul_pos (by dsimp only [w₀]; positivity)
      (Real.rpow_pos_of_pos (by linarith [ht.2]) _)
    have h2 : 0 ≤ (1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * t) ^ p :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith [ht.1]) _)
    linarith
  have hd_Aq : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt Aq (Aq' t) t := fun t ht => by
    have h1_pos : 0 < 1 + μ * t := by nlinarith [ht.1]
    have h2_pos : 0 < 1 - μ * ((m : ℝ) - 1) * t := by nlinarith [ht.1, ht.2]
    have hl1 : HasDerivAt (fun s : ℝ => 1 + μ * s) μ t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul μ).const_add 1
    have hl2 : HasDerivAt (fun s : ℝ => 1 - μ * ((m : ℝ) - 1) * s) (-(μ * ((m : ℝ) - 1))) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (μ * ((m : ℝ) - 1))).const_sub 1
    have hsum := ((hl1.rpow_const (p := q) (Or.inl (ne_of_gt h1_pos))).const_mul w₀).fun_add
      ((hl2.rpow_const (p := q) (Or.inl (ne_of_gt h2_pos))).const_mul (1 / (m : ℝ)))
    have heq : w₀ * (μ * q * (1 + μ * t) ^ (q - 1)) +
        1 / (m : ℝ) * (-(μ * ((m : ℝ) - 1)) * q * (1 - μ * ((m : ℝ) - 1) * t) ^ (q - 1)) = Aq' t := by
      dsimp only [Aq', w₀]; field_simp [ne_of_gt hmpos]; ring
    rw [heq] at hsum; exact hsum
  have hd_Ap : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt Ap (Ap' t) t := fun t ht => by
    have h1_pos : 0 < 1 - t := by linarith [ht.2]
    have h2_pos : 0 < 1 + ((m : ℝ) - 1) * t := by nlinarith [ht.1]
    have hl1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hl2 : HasDerivAt (fun s : ℝ => 1 + ((m : ℝ) - 1) * s) ((m : ℝ) - 1) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul ((m : ℝ) - 1)).const_add 1
    have hsum := ((hl1.rpow_const (p := p) (Or.inl (ne_of_gt h1_pos))).const_mul w₀).fun_add
      ((hl2.rpow_const (p := p) (Or.inl (ne_of_gt h2_pos))).const_mul (1 / (m : ℝ)))
    have heq : w₀ * (-1 * p * (1 - t) ^ (p - 1)) +
        1 / (m : ℝ) * (((m : ℝ) - 1) * p * (1 + ((m : ℝ) - 1) * t) ^ (p - 1)) = Ap' t := by
      dsimp only [Ap', w₀]; field_simp [ne_of_gt hmpos]; ring
    rw [heq] at hsum; exact hsum
  have hd_U : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt U (U' t) t := fun t ht =>
    (((hd_Aq t ht).log (ne_of_gt (hAq_pos_on t ht))).const_mul (1 / q)).fun_sub
      (((hd_Ap t ht).log (ne_of_gt (hAp_pos_on t ht))).const_mul (1 / p))
  -- Second derivative of `U` at `0`
  have hAq0 : Aq 0 = 1 := by
    dsimp only [Aq]; simp only [mul_zero, add_zero, sub_zero, Real.one_rpow, mul_one]; exact hw₀_sum
  have hAp0 : Ap 0 = 1 := by
    dsimp only [Ap]; simp only [mul_zero, add_zero, sub_zero, Real.one_rpow, mul_one]; exact hw₀_sum
  have hAq'0 : Aq' 0 = 0 := by dsimp only [Aq']; simp
  have hAp'0 : Ap' 0 = 0 := by dsimp only [Ap']; simp
  have hU0 : U 0 = 0 := by dsimp only [U]; rw [hAq0, hAp0]; simp
  have hU'0 : U' 0 = 0 := by dsimp only [U']; rw [hAq'0, hAp'0]; simp
  have hd_Aq'0 : HasDerivAt Aq' (q * (q - 1) * μ ^ 2 * ((m : ℝ) - 1)) 0 := by
    have hl1 : HasDerivAt (fun s : ℝ => 1 + μ * s) μ 0 := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul μ).const_add 1
    have hl2 : HasDerivAt (fun s : ℝ => 1 - μ * ((m : ℝ) - 1) * s) (-(μ * ((m : ℝ) - 1))) 0 := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul (μ * ((m : ℝ) - 1))).const_sub 1
    have hdiff := ((hl1.rpow_const (p := q - 1) (Or.inl (by simp))).fun_sub
      (hl2.rpow_const (p := q - 1) (Or.inl (by simp)))).const_mul (q * μ * w₀)
    have heq : q * μ * w₀ * (μ * (q - 1) * (1 + μ * 0) ^ (q - 1 - 1) -
        -(μ * ((m : ℝ) - 1)) * (q - 1) * (1 - μ * ((m : ℝ) - 1) * 0) ^ (q - 1 - 1)) =
        q * (q - 1) * μ ^ 2 * ((m : ℝ) - 1) := by
      simp only [mul_zero, add_zero, sub_zero, Real.one_rpow, mul_one]
      dsimp only [w₀]; field_simp [ne_of_gt hmpos]; ring
    rw [heq] at hdiff; exact hdiff
  have hd_Ap'0 : HasDerivAt Ap' (p * (p - 1) * ((m : ℝ) - 1)) 0 := by
    have hl1 : HasDerivAt (fun s : ℝ => 1 + ((m : ℝ) - 1) * s) ((m : ℝ) - 1) 0 := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul ((m : ℝ) - 1)).const_add 1
    have hl2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
    have hdiff := ((hl1.rpow_const (p := p - 1) (Or.inl (by simp))).fun_sub
      (hl2.rpow_const (p := p - 1) (Or.inl (by simp)))).const_mul (p * w₀)
    have heq : p * w₀ * (((m : ℝ) - 1) * (p - 1) * (1 + ((m : ℝ) - 1) * 0) ^ (p - 1 - 1) -
        -1 * (p - 1) * (1 - 0) ^ (p - 1 - 1)) = p * (p - 1) * ((m : ℝ) - 1) := by
      simp only [mul_zero, add_zero, sub_zero, Real.one_rpow, mul_one]
      dsimp only [w₀]; field_simp [ne_of_gt hmpos]; ring
    rw [heq] at hdiff; exact hdiff
  have hd_U'0 : HasDerivAt U' (((m : ℝ) - 1) * ((q - 1) * μ ^ 2 - (p - 1))) 0 := by
    have hq_div := (hd_Aq'0.fun_div (hd_Aq 0 ⟨le_rfl, by norm_num⟩) (by rw [hAq0]; norm_num)).const_mul (1 / q)
    have hp_div := (hd_Ap'0.fun_div (hd_Ap 0 ⟨le_rfl, by norm_num⟩) (by rw [hAp0]; norm_num)).const_mul (1 / p)
    have hsub := hq_div.fun_sub hp_div
    have heq : 1 / q * ((q * (q - 1) * μ ^ 2 * ((m : ℝ) - 1) * Aq 0 - Aq' 0 * Aq' 0) / Aq 0 ^ 2) -
        1 / p * ((p * (p - 1) * ((m : ℝ) - 1) * Ap 0 - Ap' 0 * Ap' 0) / Ap 0 ^ 2) =
        ((m : ℝ) - 1) * ((q - 1) * μ ^ 2 - (p - 1)) := by
      rw [hAq0, hAp0, hAq'0, hAp'0]
      field_simp [show p ≠ 0 by linarith, show q ≠ 0 by linarith]; ring
    rw [heq] at hsub; exact hsub
  -- Suppose for contradiction `(q - 1) μ² > p - 1`
  by_contra hgt
  push Not at hgt
  set d := ((m : ℝ) - 1) * ((q - 1) * μ ^ 2 - (p - 1))
  have hd_pos : 0 < d := mul_pos hm1pos (by linarith)
  have htend : Filter.Tendsto (slope U' 0) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds d) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (hd_U'0.hasDerivWithinAt (s := Set.Ici 0))
    have hdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
    rwa [hdiff] at h
  have hev : {t : ℝ | 0 < slope U' 0 t} ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    htend (lt_mem_nhds hd_pos)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set ε := min (δ / 2) (1 / 2)
  have hεpos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεle : ε ≤ 1 / 2 := min_le_right _ _
  have hU'_pos_on : ∀ t ∈ Set.Ioo 0 ε, 0 < U' t := by
    intro t ht
    have hdist : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (by linarith))
    have hs : 0 < slope U' 0 t := hδ ⟨hdist, ht.1⟩
    rw [slope_def_field, hU'0, sub_zero, sub_zero] at hs
    exact (div_pos_iff_of_pos_right ht.1).mp hs
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope U U' hεpos
    (fun t ht => (hd_U t ⟨ht.1, le_trans ht.2 hεle⟩).continuousAt.continuousWithinAt)
    (fun t ht => hd_U t ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hεle⟩)
  have hUc : 0 < U' c := hU'_pos_on c hc
  rw [hslope, hU0, sub_zero, sub_zero] at hUc
  have hUε_pos : 0 < U ε := (div_pos_iff_of_pos_right hεpos).mp hUc
  linarith [hU_nonpos ε (le_of_lt hεpos) hεle]

/-- Elementary linear algebra helper: any 3 linear equations in `n ≥ 4` unknowns have a
    nonzero solution. -/
private lemma exists_nonzero_kernel_3 {n : ℕ} (hn : 4 ≤ n) (a b : Fin n → ℝ) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ (∑ i, v i = 0) ∧ (∑ i, v i * a i = 0) ∧ (∑ i, v i * b i = 0) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v j =>
        if j = 0 then ∑ i, v i
        else if j = 1 then ∑ i, v i * a i
        else ∑ i, v i * b i
      map_add' := fun u v => by
        ext j; dsimp only [Pi.add_apply]; split_ifs <;>
          simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        ext j; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;>
          simp only [mul_assoc, ← Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp [Fintype.card_fin] at hle
    omega
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hLv : L v = 0 := LinearMap.mem_ker.mp hv_mem
  refine ⟨v, hv_ne, ?_, ?_, ?_⟩
  · have := congrFun hLv 0; simpa [L] using this
  · have := congrFun hLv 1; simpa [L] using this
  · have := congrFun hLv 2; simpa [L] using this

/-- **Lemma 7.2 (Finite-dimensional Carathéodory 3-point reduction):**
    Any finite discrete probability measure on `[0, b]` can be compressed to a 3-point discrete
    probability measure on `[0, b]` preserving `E[f]` and `E[g]` and not decreasing `E[h]`. -/
private lemma caratheodory_reduce_3 {n : ℕ} (b : ℝ)
    (y w : Fin n → ℝ) (hy0 : ∀ i, 0 ≤ y i) (hyb : ∀ i, y i ≤ b)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (f g h : ℝ → ℝ) :
    ∃ (y' w' : Fin 3 → ℝ),
      (∀ j, 0 ≤ y' j) ∧ (∀ j, y' j ≤ b) ∧
      (∀ j, 0 ≤ w' j) ∧ (∑ j, w' j = 1) ∧
      (∑ j, w' j * f (y' j) = ∑ i, w i * f (y i)) ∧
      (∑ j, w' j * g (y' j) = ∑ i, w i * g (y i)) ∧
      (∑ i, w i * h (y i) ≤ ∑ j, w' j * h (y' j)) := by
  induction n with
  | zero =>
    exfalso; simp at hw1
  | succ k ih =>
    by_cases hk : k < 3
    · -- Base case `k + 1 ≤ 3`: pad with 0-weight copies of `y 0`
      let y' : Fin 3 → ℝ := fun j => if hj : j.1 < k + 1 then y ⟨j.1, hj⟩ else y ⟨0, by omega⟩
      let w' : Fin 3 → ℝ := fun j => if hj : j.1 < k + 1 then w ⟨j.1, hj⟩ else 0
      have hsum_eq : ∀ φ : ℝ → ℝ, ∑ j : Fin 3, w' j * φ (y' j) = ∑ i : Fin (k + 1), w i * φ (y i) := by
        intro φ
        have hkcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hkcases with rfl | rfl | rfl
        · simp [w', y']
        · simp [Fin.sum_univ_three, Fin.sum_univ_two, w', y']
        · simp [Fin.sum_univ_three, w', y']
      have hw'_sum : ∑ j : Fin 3, w' j = 1 := by
        have := hsum_eq (fun _ => 1)
        simpa [hw1] using this
      refine ⟨y', w', ?_, ?_, ?_, hw'_sum, hsum_eq f, hsum_eq g, le_of_eq (hsum_eq h).symm⟩
      · intro j; dsimp only [y']; split_ifs <;> exact hy0 _
      · intro j; dsimp only [y']; split_ifs <;> exact hyb _
      · intro j; dsimp only [w']; split_ifs
        · exact hw0 _
        · exact le_rfl
    · -- Inductive step `4 ≤ k + 1`: eliminate one zero weight (directly or via kernel step)
      have hn4 : 4 ≤ k + 1 := by omega
      have hdrop : ∀ (w1 : Fin (k + 1) → ℝ) (idx : Fin (k + 1)),
          (∀ i, 0 ≤ w1 i) → (∑ i, w1 i = 1) → w1 idx = 0 →
          (∑ i, w1 i * f (y i) = ∑ i, w i * f (y i)) →
          (∑ i, w1 i * g (y i) = ∑ i, w i * g (y i)) →
          (∑ i, w i * h (y i) ≤ ∑ i, w1 i * h (y i)) →
          ∃ (y' w' : Fin 3 → ℝ),
            (∀ j, 0 ≤ y' j) ∧ (∀ j, y' j ≤ b) ∧
            (∀ j, 0 ≤ w' j) ∧ (∑ j, w' j = 1) ∧
            (∑ j, w' j * f (y' j) = ∑ i, w i * f (y i)) ∧
            (∑ j, w' j * g (y' j) = ∑ i, w i * g (y i)) ∧
            (∑ i, w i * h (y i) ≤ ∑ j, w' j * h (y' j)) := by
        intro w1 idx hw1_nn hw1_sum hidx hfeq hgeq hheq
        let ysub : Fin k → ℝ := fun i => y (idx.succAbove i)
        let wsub : Fin k → ℝ := fun i => w1 (idx.succAbove i)
        have hsum_drop : ∀ ψ : Fin (k + 1) → ℝ, ψ idx = 0 →
            ∑ i : Fin k, ψ (idx.succAbove i) = ∑ i : Fin (k + 1), ψ i := by
          intro ψ hψ
          rw [Fin.sum_univ_succAbove ψ idx, hψ, zero_add]
        have hwsub_sum : ∑ i : Fin k, wsub i = 1 := by
          rw [hsum_drop w1 hidx, hw1_sum]
        obtain ⟨y', w', hy'0, hy'b, hw'0, hw'1, hf', hg', hh'⟩ :=
          ih ysub wsub (fun i => hy0 _) (fun i => hyb _) (fun i => hw1_nn _) hwsub_sum
        refine ⟨y', w', hy'0, hy'b, hw'0, hw'1, ?_, ?_, ?_⟩
        · rw [hf', hsum_drop (fun i => w1 i * f (y i)) (by simp [hidx]), hfeq]
        · rw [hg', hsum_drop (fun i => w1 i * g (y i)) (by simp [hidx]), hgeq]
        · exact le_trans hheq (by rw [← hsum_drop (fun i => w1 i * h (y i)) (by simp [hidx])]; exact hh')
      by_cases hex0 : ∃ idx : Fin (k + 1), w idx = 0
      · obtain ⟨idx, hidx⟩ := hex0
        exact hdrop w idx hw0 hw1 hidx rfl rfl le_rfl
      · push Not at hex0
        have hw_pos : ∀ i, 0 < w i := fun i => lt_of_le_of_ne (hw0 i) (Ne.symm (hex0 i))
        obtain ⟨v0, hv0_ne, hv0_sum, hv0_f, hv0_g⟩ :=
          exists_nonzero_kernel_3 hn4 (fun i => f (y i)) (fun i => g (y i))
        -- Choose sign of `v` so that `0 ≤ ∑ v i * h (y i)`
        obtain ⟨v, hv_ne, hv_sum, hv_f, hv_g, hv_h⟩ :
            ∃ v : Fin (k + 1) → ℝ, v ≠ 0 ∧ (∑ i, v i = 0) ∧
              (∑ i, v i * f (y i) = 0) ∧ (∑ i, v i * g (y i) = 0) ∧
              (0 ≤ ∑ i, v i * h (y i)) := by
          rcases le_total 0 (∑ i, v0 i * h (y i)) with hh | hh
          · exact ⟨v0, hv0_ne, hv0_sum, hv0_f, hv0_g, hh⟩
          · refine ⟨-v0, neg_ne_zero.mpr hv0_ne, ?_, ?_, ?_, ?_⟩
            · simp [hv0_sum]
            · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hv0_f, neg_zero]
            · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hv0_g, neg_zero]
            · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; linarith
        -- Since `v ≠ 0` and `∑ v = 0`, some `v i < 0`
        let Sneg : Finset (Fin (k + 1)) := Finset.univ.filter fun i => v i < 0
        have hSneg : Sneg.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hv_nn : ∀ i, 0 ≤ v i := by
            intro i; by_contra hlt
            have : i ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hlt⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this
          have hvz : ∀ i, v i = 0 := fun i =>
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hv_nn j).mp hv_sum i (Finset.mem_univ i)
          exact hv_ne (funext hvz)
        obtain ⟨idx, hidx_mem, hidx_min⟩ := Finset.exists_min_image Sneg (fun i => -w i / v i) hSneg
        have hv_idx : v idx < 0 := (Finset.mem_filter.mp hidx_mem).2
        set t : ℝ := -w idx / v idx
        have ht_pos : 0 < t := div_pos_of_neg_of_neg (neg_lt_zero.mpr (hw_pos idx)) hv_idx
        let w1 : Fin (k + 1) → ℝ := fun i => w i + t * v i
        have hw1_nn : ∀ i, 0 ≤ w1 i := by
          intro i
          dsimp only [w1]
          rcases le_or_gt 0 (v i) with hvi | hvi
          · have : 0 ≤ t * v i := mul_nonneg (le_of_lt ht_pos) hvi
            linarith [hw0 i]
          · have hi_mem : i ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
            have htle : t ≤ -w i / v i := hidx_min i hi_mem
            have hmul := mul_le_mul_of_nonpos_right htle (le_of_lt hvi)
            rw [div_mul_cancel₀ _ (ne_of_lt hvi)] at hmul
            linarith
        have hw1_idx : w1 idx = 0 := by
          dsimp only [w1, t]; field_simp [ne_of_lt hv_idx]; ring
        have hw1_sum : ∑ i, w1 i = 1 := by
          dsimp only [w1]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hv_sum, mul_zero, add_zero]
        have hw1_f : ∑ i, w1 i * f (y i) = ∑ i, w i * f (y i) := by
          dsimp only [w1]
          have hrew : ∀ i, (w i + t * v i) * f (y i) = w i * f (y i) + t * (v i * f (y i)) :=
            fun i => by ring
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hv_f, mul_zero, add_zero]
        have hw1_g : ∑ i, w1 i * g (y i) = ∑ i, w i * g (y i) := by
          dsimp only [w1]
          have hrew : ∀ i, (w i + t * v i) * g (y i) = w i * g (y i) + t * (v i * g (y i)) :=
            fun i => by ring
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hv_g, mul_zero, add_zero]
        have hw1_h : ∑ i, w i * h (y i) ≤ ∑ i, w1 i * h (y i) := by
          dsimp only [w1]
          have hrew : ∀ i, (w i + t * v i) * h (y i) = w i * h (y i) + t * (v i * h (y i)) :=
            fun i => by ring
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
          have : 0 ≤ t * ∑ i, v i * h (y i) := mul_nonneg (le_of_lt ht_pos) hv_h
          linarith
        exact hdrop w1 idx hw1_nn hw1_sum hw1_idx hw1_f hw1_g hw1_h

/-- Finite-dimensional 3-point mixture tuple `(b, y, w)` representing
    `ν = (1/m) δ_b + ((m-1)/m) ∑_{j=0}^2 w_j δ_{y_j}` on `[0, b]` with mean `1`. -/
private abbrev Mix3 := ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)

private def Km (m : ℕ) : Set Mix3 :=
  {z | 1 ≤ z.1 ∧ z.1 ≤ (m : ℝ) ∧
       (∀ j : Fin 3, 0 ≤ z.2.1 j) ∧ (∀ j : Fin 3, z.2.1 j ≤ z.1) ∧
       (∀ j : Fin 3, 0 ≤ z.2.2 j) ∧ (∑ j : Fin 3, z.2.2 j = 1) ∧
       ∑ j : Fin 3, z.2.2 j * z.2.1 j = ((m : ℝ) - z.1) / ((m : ℝ) - 1)}

private def mixB (m : ℕ) (μ q : ℝ) (z : Mix3) : ℝ :=
  (1 / (m : ℝ)) * (1 + μ - μ * z.1) ^ q +
  (((m : ℝ) - 1) / (m : ℝ)) * ∑ j : Fin 3, z.2.2 j * (1 + μ - μ * z.2.1 j) ^ q

private def mixC (m : ℕ) (p : ℝ) (z : Mix3) : ℝ :=
  (1 / (m : ℝ)) * z.1 ^ p +
  (((m : ℝ) - 1) / (m : ℝ)) * ∑ j : Fin 3, z.2.2 j * (z.2.1 j) ^ p

private def mixF (m : ℕ) (μ p q : ℝ) (z : Mix3) : ℝ :=
  (mixB m μ q z) ^ (1 / q) / (mixC m p z) ^ (1 / p)

private lemma one_mem_Km {m : ℕ} (hm : 3 ≤ m) :
    ((1 : ℝ), (fun _ : Fin 3 => (1 : ℝ)), (fun j : Fin 3 => if j = 0 then (1 : ℝ) else 0)) ∈ Km m := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  refine ⟨le_rfl, by linarith, fun _ => by norm_num, fun _ => le_rfl,
    fun j => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · simp
  · simp [div_self hm1]

private lemma isCompact_Km {m : ℕ} : IsCompact (Km m) := by
  have hbox : IsCompact
      ((Set.Icc (1 : ℝ) (m : ℝ)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) (m : ℝ)) ×ˢ
         Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1))) :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc))
  have hc1 : IsClosed {z : Mix3 | ∀ j : Fin 3, z.2.1 j ≤ z.1} := by
    have heq1 : {z : Mix3 | ∀ j : Fin 3, z.2.1 j ≤ z.1} = ⋂ j : Fin 3, {z : Mix3 | z.2.1 j ≤ z.1} := by
      ext z; simp
    rw [heq1]
    exact isClosed_iInter fun j =>
      isClosed_le ((continuous_apply j).comp (continuous_fst.comp continuous_snd)) continuous_fst
  have hc2 : IsClosed {z : Mix3 | ∑ j : Fin 3, z.2.2 j = 1} :=
    isClosed_eq (by simp only [Fin.sum_univ_three]; fun_prop) continuous_const
  have hc3 : IsClosed {z : Mix3 | ∑ j : Fin 3, z.2.2 j * z.2.1 j = ((m : ℝ) - z.1) / ((m : ℝ) - 1)} :=
    isClosed_eq (by simp only [Fin.sum_univ_three]; fun_prop) (by fun_prop)
  have heq : Km m =
      ((Set.Icc (1 : ℝ) (m : ℝ)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) (m : ℝ)) ×ˢ
         Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1))) ∩
      ({z : Mix3 | ∀ j : Fin 3, z.2.1 j ≤ z.1} ∩
       ({z : Mix3 | ∑ j : Fin 3, z.2.2 j = 1} ∩
        {z : Mix3 | ∑ j : Fin 3, z.2.2 j * z.2.1 j = ((m : ℝ) - z.1) / ((m : ℝ) - 1)})) := by
    ext z
    simp only [Km, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_univ_pi, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, hm', hy0, hyb, hw0, hw1, hmean⟩
      refine ⟨⟨⟨h1, hm'⟩, ⟨fun j => ⟨hy0 j, le_trans (hyb j) hm'⟩, fun j => ⟨hw0 j, ?_⟩⟩⟩,
        hyb, hw1, hmean⟩
      calc z.2.2 j ≤ ∑ i : Fin 3, z.2.2 i := Finset.single_le_sum (fun i _ => hw0 i) (Finset.mem_univ j)
        _ = 1 := hw1
    · rintro ⟨⟨⟨h1, hm'⟩, ⟨hy, hw⟩⟩, hyb, hw1, hmean⟩
      exact ⟨h1, hm', fun j => (hy j).1, hyb, fun j => (hw j).1, hw1, hmean⟩
  rw [heq]
  exact hbox.inter_right (hc1.inter (hc2.inter hc3))

/-- Jensen lower bound `1 ≤ mixC m p z` and `1 ≤ mixB m μ q z` on `Km m`. -/
private lemma one_le_mixC_and_mixB {m : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1)) (hp : 1 < p) (hq : 1 < q)
    {z : Mix3} (hz : z ∈ Km m) :
    1 ≤ mixC m p z ∧ 1 ≤ mixB m μ q z := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hmμ : (m : ℝ) * μ ≤ 1 + μ := by
    have := mul_le_mul_of_nonneg_right hμ1 (le_of_lt hm1pos)
    rw [one_div_mul_cancel (ne_of_gt hm1pos)] at this
    linarith
  obtain ⟨hb1, hbm, hy0, hyb, hw0, hw1, hmean⟩ := hz
  let wt : Fin 4 → ℝ := ![1 / (m : ℝ), (((m : ℝ) - 1) / (m : ℝ)) * z.2.2 0,
    (((m : ℝ) - 1) / (m : ℝ)) * z.2.2 1, (((m : ℝ) - 1) / (m : ℝ)) * z.2.2 2]
  have hwt_nn : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ wt i := fun i _ => by
    fin_cases i
    · simp [wt]
    · simp [wt]; exact mul_nonneg (by positivity) (hw0 0)
    · simp [wt]; exact mul_nonneg (by positivity) (hw0 1)
    · simp [wt]; exact mul_nonneg (by positivity) (hw0 2)
  have hwt_sum : ∑ i : Fin 4, wt i = 1 := by
    rw [Fin.sum_univ_four]
    simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hw1' : z.2.2 0 + z.2.2 1 + z.2.2 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
    have hfac : 1 / (m : ℝ) + ((m : ℝ) - 1) / (m : ℝ) * z.2.2 0 +
        ((m : ℝ) - 1) / (m : ℝ) * z.2.2 1 + ((m : ℝ) - 1) / (m : ℝ) * z.2.2 2 =
        1 / (m : ℝ) + ((m : ℝ) - 1) / (m : ℝ) * (z.2.2 0 + z.2.2 1 + z.2.2 2) := by ring
    rw [hfac, hw1']; field_simp [ne_of_gt hmpos]; ring
  have hmean' : z.2.2 0 * z.2.1 0 + z.2.2 1 * z.2.1 1 + z.2.2 2 * z.2.1 2 =
      ((m : ℝ) - z.1) / ((m : ℝ) - 1) := by simpa [Fin.sum_univ_three] using hmean
  constructor
  · let pt : Fin 4 → ℝ := ![z.1, z.2.1 0, z.2.1 1, z.2.1 2]
    have hpt_nn : ∀ i ∈ (Finset.univ : Finset (Fin 4)), pt i ∈ Set.Ici (0 : ℝ) := fun i _ => by
      fin_cases i
      · simp [pt]; linarith
      · exact hy0 0
      · exact hy0 1
      · exact hy0 2
    have hj := (convexOn_rpow (le_of_lt hp)).map_sum_le hwt_nn hwt_sum hpt_nn
    have hmean_pt : ∑ i : Fin 4, wt i • pt i = 1 := by
      rw [Fin.sum_univ_four]
      simp only [smul_eq_mul, wt, pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hfac : 1 / (m : ℝ) * z.1 + ((m : ℝ) - 1) / (m : ℝ) * z.2.2 0 * z.2.1 0 +
          ((m : ℝ) - 1) / (m : ℝ) * z.2.2 1 * z.2.1 1 + ((m : ℝ) - 1) / (m : ℝ) * z.2.2 2 * z.2.1 2 =
          1 / (m : ℝ) * z.1 + ((m : ℝ) - 1) / (m : ℝ) *
            (z.2.2 0 * z.2.1 0 + z.2.2 1 * z.2.1 1 + z.2.2 2 * z.2.1 2) := by ring
      rw [hfac, hmean']; field_simp [ne_of_gt hmpos, ne_of_gt hm1pos]; ring
    have hrhs : ∑ i : Fin 4, wt i • (pt i) ^ p = mixC m p z := by
      rw [Fin.sum_univ_four]; unfold mixC; rw [Fin.sum_univ_three]
      simp only [smul_eq_mul, wt, pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hmean_pt, Real.one_rpow, hrhs] at hj
    exact hj
  · let pt : Fin 4 → ℝ := ![1 + μ - μ * z.1, 1 + μ - μ * z.2.1 0,
      1 + μ - μ * z.2.1 1, 1 + μ - μ * z.2.1 2]
    have hpt_nn : ∀ i ∈ (Finset.univ : Finset (Fin 4)), pt i ∈ Set.Ici (0 : ℝ) := fun i _ => by
      fin_cases i
      · dsimp only [pt]; show 0 ≤ 1 + μ - μ * z.1; nlinarith
      · dsimp only [pt]; show 0 ≤ 1 + μ - μ * z.2.1 0; have := hyb 0; nlinarith
      · dsimp only [pt]; show 0 ≤ 1 + μ - μ * z.2.1 1; have := hyb 1; nlinarith
      · dsimp only [pt]; show 0 ≤ 1 + μ - μ * z.2.1 2; have := hyb 2; nlinarith
    have hj := (convexOn_rpow (le_of_lt hq)).map_sum_le hwt_nn hwt_sum hpt_nn
    have hmean_pt : ∑ i : Fin 4, wt i • pt i = 1 := by
      rw [Fin.sum_univ_four]
      simp only [smul_eq_mul, wt, pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hw1' : z.2.2 0 + z.2.2 1 + z.2.2 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
      have hfac : 1 / (m : ℝ) * (1 + μ - μ * z.1) +
          ((m : ℝ) - 1) / (m : ℝ) * z.2.2 0 * (1 + μ - μ * z.2.1 0) +
          ((m : ℝ) - 1) / (m : ℝ) * z.2.2 1 * (1 + μ - μ * z.2.1 1) +
          ((m : ℝ) - 1) / (m : ℝ) * z.2.2 2 * (1 + μ - μ * z.2.1 2) =
          (1 + μ) * (1 / (m : ℝ) + ((m : ℝ) - 1) / (m : ℝ) * (z.2.2 0 + z.2.2 1 + z.2.2 2)) -
          μ * (1 / (m : ℝ) * z.1 + ((m : ℝ) - 1) / (m : ℝ) *
            (z.2.2 0 * z.2.1 0 + z.2.2 1 * z.2.1 1 + z.2.2 2 * z.2.1 2)) := by ring
      rw [hfac, hw1', hmean']; field_simp [ne_of_gt hmpos, ne_of_gt hm1pos]; ring
    have hrhs : ∑ i : Fin 4, wt i • (pt i) ^ q = mixB m μ q z := by
      rw [Fin.sum_univ_four]; unfold mixB; rw [Fin.sum_univ_three]
      simp only [smul_eq_mul, wt, pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hmean_pt, Real.one_rpow, hrhs] at hj
    exact hj

private lemma continuousOn_mixF {m : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1)) (hp : 1 < p) (hq : 1 < q) :
    ContinuousOn (mixF m μ p q) (Km m) := by
  have hB : Continuous (mixB m μ q) := by
    unfold mixB; simp only [Fin.sum_univ_three]
    have hp0 : ∀ x : ℝ, x ≠ 0 ∨ (0 : ℝ) ≤ q := fun _ => Or.inr (by linarith)
    refine (continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_fst)).rpow_const
      fun _ => Or.inr (by linarith))).add (continuous_const.mul ?_)
    have hterm : ∀ j : Fin 3, Continuous (fun z : Mix3 => z.2.2 j * (1 + μ - μ * z.2.1 j) ^ q) := fun j =>
      ((continuous_apply j).comp (continuous_snd.comp continuous_snd)).mul
        ((continuous_const.sub (continuous_const.mul ((continuous_apply j).comp
          (continuous_fst.comp continuous_snd)))).rpow_const fun _ => Or.inr (by linarith))
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  have hC : Continuous (mixC m p) := by
    unfold mixC; simp only [Fin.sum_univ_three]
    refine (continuous_const.mul (continuous_fst.rpow_const fun _ => Or.inr (by linarith))).add
      (continuous_const.mul ?_)
    have hterm : ∀ j : Fin 3, Continuous (fun z : Mix3 => z.2.2 j * (z.2.1 j) ^ p) := fun j =>
      ((continuous_apply j).comp (continuous_snd.comp continuous_snd)).mul
        (((continuous_apply j).comp (continuous_fst.comp continuous_snd)).rpow_const
          fun _ => Or.inr (by linarith))
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  have hnum : Continuous (fun z : Mix3 => (mixB m μ q z) ^ (1 / q)) :=
    hB.rpow_const fun _ => Or.inr (by positivity)
  have hden : Continuous (fun z : Mix3 => (mixC m p z) ^ (1 / p)) :=
    hC.rpow_const fun _ => Or.inr (by positivity)
  refine hnum.continuousOn.div hden.continuousOn fun z hz => ?_
  have hC1 : 1 ≤ mixC m p z := (one_le_mixC_and_mixB hm hμ0 hμ1 hp hq hz).1
  exact ne_of_gt (Real.rpow_pos_of_pos (by linarith) _)

private lemma exists_max_mixF {m : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1)) (hp : 1 < p) (hq : 1 < q) :
    ∃ z ∈ Km m, IsMaxOn (mixF m μ p q) (Km m) z :=
  isCompact_Km.exists_isMaxOn ⟨_, one_mem_Km hm⟩ (continuousOn_mixF hm hμ0 hμ1 hp hq)

/-- Every `f ∈ simplex m` is dominated by some `z ∈ Km m` via Carathéodory 3-point reduction. -/
private lemma embed_simplex_le_Km {m : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1)) (hp : 1 < p) (hq : 1 < q)
    {f : Fin m → ℝ} (hf : f ∈ simplex m) :
    ∃ z ∈ Km m, Phi (-μ) p q f ≤ mixF m μ p q z := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) f
    ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  set b : ℝ := f i0
  have hsum_f : ∑ i : Fin m, f i = (m : ℝ) := by
    have := hf.2; unfold avg at this; field_simp [ne_of_gt hmpos] at this; linarith
  have hb1 : 1 ≤ b := by
    have hle : ∑ i : Fin m, f i ≤ ∑ _i : Fin m, b := Finset.sum_le_sum fun i _ => hi0_max i (Finset.mem_univ i)
    rw [hsum_f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    nlinarith
  have hbm : b ≤ (m : ℝ) := by
    calc b = f i0 := rfl
      _ ≤ ∑ i : Fin m, f i := Finset.single_le_sum (fun i _ => hf.1 i) (Finset.mem_univ i0)
      _ = (m : ℝ) := hsum_f
  -- Index the remaining `m - 1` coordinates via `Fin (m - 1)`
  have hm_eq : m - 1 + 1 = m := by omega
  let e : Fin (m - 1 + 1) ≃ Fin m := finCongr hm_eq
  let i0' : Fin (m - 1 + 1) := e.symm i0
  let y : Fin (m - 1) → ℝ := fun i => f (e (i0'.succAbove i))
  let w : Fin (m - 1) → ℝ := fun _ => 1 / ((m : ℝ) - 1)
  have hw_sum : ∑ i : Fin (m - 1), w i = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    field_simp [ne_of_gt hm1pos]
  have hsum_split : ∀ φ : ℝ → ℝ,
      ∑ i : Fin m, φ (f i) = φ b + ∑ i : Fin (m - 1), φ (y i) := by
    intro φ
    rw [← Equiv.sum_comp e (fun i => φ (f i)), Fin.sum_univ_succAbove _ i0']
    simp [i0', b, y]
  obtain ⟨y', w', hy'0, hy'b, hw'0, hw'1, hmean_eq, hp_eq, hq_le⟩ :=
    caratheodory_reduce_3 b y w (fun i => hf.1 _) (fun i => hi0_max _ (Finset.mem_univ _))
      (fun _ => by dsimp only [w]; positivity) hw_sum id (fun x => x ^ p)
      (fun x => (1 + μ - μ * x) ^ q)
  have hmean_y : ∑ i : Fin (m - 1), w i * y i = ((m : ℝ) - b) / ((m : ℝ) - 1) := by
    dsimp only [w]
    rw [← Finset.mul_sum]
    have h1 := hsum_split id
    simp only [id_eq] at h1
    rw [hsum_f] at h1
    have : ∑ i : Fin (m - 1), y i = (m : ℝ) - b := by linarith
    rw [this]; ring
  let z : Mix3 := (b, y', w')
  have hz_mem : z ∈ Km m := ⟨hb1, hbm, hy'0, hy'b, hw'0, hw'1, by
    simpa only [id_eq] using hmean_eq.trans hmean_y⟩
  have hC_eq : meanPow p f = mixC m p z := by
    unfold meanPow mixC z
    rw [hsum_split (fun x => x ^ p)]
    have hpy : ∑ i : Fin (m - 1), w i * (y i) ^ p = (1 / ((m : ℝ) - 1)) * ∑ i : Fin (m - 1), (y i) ^ p := by
      dsimp only [w]; rw [← Finset.mul_sum]
    rw [hp_eq, hpy]
    field_simp [ne_of_gt hmpos, ne_of_gt hm1pos]
  have hB_le : meanPow q (Tlam (-μ) f) ≤ mixB m μ q z := by
    unfold meanPow mixB z
    have hT_eq : ∀ i, Tlam (-μ) f i = 1 + μ - μ * f i := by
      intro i; unfold Tlam; rw [hf.2]; ring
    simp_rw [hT_eq]
    rw [hsum_split (fun x => (1 + μ - μ * x) ^ q)]
    have hqy : ∑ i : Fin (m - 1), w i * (1 + μ - μ * y i) ^ q =
        (1 / ((m : ℝ) - 1)) * ∑ i : Fin (m - 1), (1 + μ - μ * y i) ^ q := by
      dsimp only [w]; rw [← Finset.mul_sum]
    rw [hqy] at hq_le
    have hmul := mul_le_mul_of_nonneg_left hq_le (show (0 : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) by positivity)
    have hlhs : ((m : ℝ) - 1) / (m : ℝ) * (1 / ((m : ℝ) - 1) * ∑ i : Fin (m - 1), (1 + μ - μ * y i) ^ q) =
        1 / (m : ℝ) * ∑ i : Fin (m - 1), (1 + μ - μ * y i) ^ q := by
      field_simp [ne_of_gt hmpos, ne_of_gt hm1pos]
    rw [hlhs] at hmul
    linarith
  refine ⟨z, hz_mem, ?_⟩
  unfold Phi normR mixF
  rw [hC_eq]
  have hC_pos : 0 < (mixC m p z) ^ (1 / p) :=
    Real.rpow_pos_of_pos (by linarith [(one_le_mixC_and_mixB hm hμ0 hμ1 hp hq hz_mem).1]) _
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (meanPow_nonneg (Tlam_nonneg hm2 (by linarith) (by linarith) hf.1))
      hB_le (by positivity))
    (le_of_lt hC_pos)

/-- Any finite `n`-point mixture on `[0, b]` with mean `(m - b)/(m - 1)` is bounded by `mixF zstar`. -/
private lemma finite_mix_le_max_Km {m n : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1)) (hp : 1 < p) (hq : 1 < q)
    {zstar : Mix3} (hmax : IsMaxOn (mixF m μ p q) (Km m) zstar)
    {b : ℝ} (hb1 : 1 ≤ b) (hbm : b ≤ (m : ℝ))
    (y w : Fin n → ℝ) (hy0 : ∀ i, 0 ≤ y i) (hyb : ∀ i, y i ≤ b)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hmean : ∑ i, w i * y i = ((m : ℝ) - b) / ((m : ℝ) - 1)) :
    ((1 / (m : ℝ)) * (1 + μ - μ * b) ^ q +
      (((m : ℝ) - 1) / (m : ℝ)) * ∑ i, w i * (1 + μ - μ * y i) ^ q) ^ (1 / q) /
    ((1 / (m : ℝ)) * b ^ p +
      (((m : ℝ) - 1) / (m : ℝ)) * ∑ i, w i * (y i) ^ p) ^ (1 / p) ≤ mixF m μ p q zstar := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hmμ : (m : ℝ) * μ ≤ 1 + μ := by
    have := mul_le_mul_of_nonneg_right hμ1 (le_of_lt hm1pos)
    rw [one_div_mul_cancel (ne_of_gt hm1pos)] at this; linarith
  obtain ⟨y', w', hy'0, hy'b, hw'0, hw'1, hmean', hp', hq'⟩ :=
    caratheodory_reduce_3 b y w hy0 hyb hw0 hw1 id (fun x => x ^ p) (fun x => (1 + μ - μ * x) ^ q)
  let z : Mix3 := (b, y', w')
  have hz_mem : z ∈ Km m := ⟨hb1, hbm, hy'0, hy'b, hw'0, hw'1, by
    simpa only [id_eq] using hmean'.trans hmean⟩
  have hC_eq : (1 / (m : ℝ)) * b ^ p + (((m : ℝ) - 1) / (m : ℝ)) * ∑ i, w i * (y i) ^ p =
      mixC m p z := by
    unfold mixC z; rw [hp']
  have hB_nn : 0 ≤ (1 / (m : ℝ)) * (1 + μ - μ * b) ^ q +
      (((m : ℝ) - 1) / (m : ℝ)) * ∑ i, w i * (1 + μ - μ * y i) ^ q := by
    refine add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith) _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hw0 i) (Real.rpow_nonneg (by have := hyb i; nlinarith) _)))
  have hB_le : (1 / (m : ℝ)) * (1 + μ - μ * b) ^ q +
      (((m : ℝ) - 1) / (m : ℝ)) * ∑ i, w i * (1 + μ - μ * y i) ^ q ≤ mixB m μ q z := by
    unfold mixB z
    have := mul_le_mul_of_nonneg_left hq' (show (0 : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) by positivity)
    linarith
  have hC_pos : 0 < (mixC m p z) ^ (1 / p) :=
    Real.rpow_pos_of_pos (by linarith [(one_le_mixC_and_mixB hm hμ0 hμ1 hp hq hz_mem).1]) _
  calc _ ≤ mixF m μ p q z := by
        rw [hC_eq]; unfold mixF
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hB_nn hB_le (by positivity)) (le_of_lt hC_pos)
    _ ≤ mixF m μ p q zstar := hmax hz_mem

/-- Helper: concave function on `[0, 1]` from antitone derivative on `(0, 1)`. -/
private lemma concave_combo_of_deriv_antitone {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hanti : AntitoneOn f' (Set.Ioo (0 : ℝ) 1))
    {y θ : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    θ * f y + (1 - θ) * f 1 ≤ f (θ * y + (1 - θ) * 1) := by
  set y' := θ * y + (1 - θ) * 1
  have hy_lt_y' : y < y' := by dsimp only [y']; nlinarith
  have hy'_lt_1 : y' < 1 := by dsimp only [y']; nlinarith
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' hy_lt_y'
    (hcont.mono (Set.Icc_subset_Icc hy0 (le_of_lt hy'_lt_1)))
    (fun t ht => hderiv t ⟨lt_of_le_of_lt hy0 ht.1, lt_trans ht.2 hy'_lt_1⟩)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f f' hy'_lt_1
    (hcont.mono (Set.Icc_subset_Icc (le_trans hy0 (le_of_lt hy_lt_y')) le_rfl))
    (fun t ht => hderiv t ⟨lt_of_le_of_lt hy0 (lt_trans hy_lt_y' ht.1), ht.2⟩)
  have hle : f' c₂ ≤ f' c₁ :=
    hanti ⟨lt_of_le_of_lt hy0 hc₁.1, lt_trans hc₁.2 hy'_lt_1⟩
      ⟨lt_of_le_of_lt hy0 (lt_trans hy_lt_y' hc₂.1), hc₂.2⟩
      (le_of_lt (lt_trans hc₁.2 hc₂.1))
  rw [hs₁, hs₂] at hle
  have hd1 : y' - y = (1 - θ) * (1 - y) := by dsimp only [y']; ring
  have hd2 : 1 - y' = θ * (1 - y) := by dsimp only [y']; ring
  rw [hd1, hd2] at hle
  have h1my : 0 < 1 - y := by linarith
  have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ θ * (1 - θ) * (1 - y) by positivity)
  have hlhs : (f 1 - f y') / (θ * (1 - y)) * (θ * (1 - θ) * (1 - y)) = (1 - θ) * (f 1 - f y') := by
    field_simp [ne_of_gt hθ0, ne_of_gt h1my]
  have hrhs : (f y' - f y) / ((1 - θ) * (1 - y)) * (θ * (1 - θ) * (1 - y)) = θ * (f y' - f y) := by
    field_simp [show 1 - θ ≠ 0 by linarith, ne_of_gt h1my]
  rw [hlhs, hrhs] at hmul
  linarith

/-- Elementary 1D bound `(1 + μ - μ x)^(q - 2) * x^(2 - p) ≤ 1` on `(0, 1)` for `1 < p < 1 + μ`,
    `2 < q`, `(q - 1) μ² ≤ p - 1`. -/
private lemma neg_corr_prod_le_one {μ p q : ℝ}
    (hμ0 : 0 < μ) (hp : 1 < p) (hp_lt : p < 1 + μ) (hq2 : 2 < q)
    (hspec : (q - 1) * μ ^ 2 ≤ p - 1) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, (1 + μ - μ * x) ^ (q - 2) * x ^ (2 - p) ≤ 1 := by
  have hpq : p < q := by
    have hμ_le1 : μ ≤ 1 := by
      have : (q - 1) * μ ^ 2 ≤ μ := by linarith
      nlinarith
    linarith
  let g : ℝ → ℝ := fun t => (q - 2) * Real.log (1 + μ - μ * t) + (2 - p) * Real.log t
  have hg_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivAt g (((2 - p) * (1 + μ) - (q - p) * μ * t) / (t * (1 + μ - μ * t))) t := by
    intro t ht
    have hu : 0 < 1 + μ - μ * t := by nlinarith [ht.2]
    have hl : HasDerivAt (fun s : ℝ => 1 + μ - μ * s) (-μ) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul μ).const_sub (1 + μ)
    have h1 := (hl.log (ne_of_gt hu)).const_mul (q - 2)
    have h2 := (Real.hasDerivAt_log (ne_of_gt ht.1)).const_mul (2 - p)
    have hsum := h1.fun_add h2
    have heq : (q - 2) * (-μ / (1 + μ - μ * t)) + (2 - p) * t⁻¹ =
        ((2 - p) * (1 + μ) - (q - p) * μ * t) / (t * (1 + μ - μ * t)) := by
      field_simp [ne_of_gt ht.1, ne_of_gt hu]; ring
    rw [heq] at hsum; exact hsum
  have hnum_pos : 0 < (2 - p) - (q - 2) * μ := by
    have hspec' : (q - 2) * μ ≤ (p - 1) / μ - μ := by
      have h1 : (q - 1) * μ ≤ (p - 1) / μ := by rw [le_div_iff₀ hμ0]; nlinarith
      linarith
    have hident : 2 - p - ((p - 1) / μ - μ) = (1 + μ - p) * (1 + 1 / μ) := by
      field_simp [ne_of_gt hμ0]; ring
    have : 0 < (1 + μ - p) * (1 + 1 / μ) := mul_pos (by linarith) (by positivity)
    linarith
  have hg_mono : MonotoneOn g (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ioc] at ht
        exact (hg_deriv t ⟨ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ioc] at ht
        rw [(hg_deriv t ⟨ht.1, le_of_lt ht.2⟩).deriv]
        have hu : 0 < 1 + μ - μ * t := by nlinarith [ht.2]
        have hqpμ : 0 < (q - p) * μ := mul_pos (by linarith) hμ0
        have hmt : (q - p) * μ * t ≤ (q - p) * μ * 1 :=
          mul_le_mul_of_nonneg_left (le_of_lt ht.2) (le_of_lt hqpμ)
        have hnum_ge : (2 - p) - (q - 2) * μ ≤ (2 - p) * (1 + μ) - (q - p) * μ * t := by
          have : (2 - p) * (1 + μ) - (q - p) * μ * 1 = (2 - p) - (q - 2) * μ := by ring
          linarith
        exact le_of_lt (div_pos (by linarith) (mul_pos ht.1 hu)))
  intro x hx
  have hgx_le : g x ≤ g 1 := hg_mono ⟨hx.1, le_of_lt hx.2⟩ ⟨zero_lt_one, le_rfl⟩ (le_of_lt hx.2)
  have hg1 : g 1 = 0 := by dsimp only [g]; simp
  rw [hg1] at hgx_le
  have hu : 0 < 1 + μ - μ * x := by nlinarith [hx.2]
  have hexp := Real.exp_le_exp.mpr hgx_le
  rw [Real.exp_zero] at hexp
  have heq : Real.exp (g x) = (1 + μ - μ * x) ^ (q - 2) * x ^ (2 - p) := by
    dsimp only [g]
    rw [Real.exp_add, Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hx.1]
    ring_nf
  rwa [heq] at hexp

/-- **Lemma 7.5 (Weight transfer via `[0, 1]`-concavity of `Ψ_c`):**
    If `(q - 1) μ² ≤ p - 1`, `1 < p < 1 + μ`, `2 < q`, and `h2v` holds, then every mean-1
    two-point mixture `w* δ_{y₁} + (1 - w*) δ_{b*}` with `0 ≤ y₁ < 1 < b* < m` and
    `0 < w* ≤ (m - 1) / m` satisfies `F ≤ 1`. -/
private lemma weight_transfer_neg {m : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1))
    (hp : 1 < p) (hp_lt : p < 1 + μ) (hq2 : 2 < q)
    (hspec : (q - 1) * μ ^ 2 ≤ p - 1)
    (h2v : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → IsTwoValued f → normR q (Tlam (-μ) f) ≤ normR p f)
    {y₁ b w : ℝ} (hy₁0 : 0 ≤ y₁) (hy₁1 : y₁ < 1) (hb1 : 1 < b) (hbm : b < (m : ℝ))
    (hw0 : 0 < w) (hw_le : w ≤ ((m : ℝ) - 1) / (m : ℝ))
    (hmean : w * y₁ + (1 - w) * b = 1) :
    w * (1 + μ - μ * y₁) ^ q + (1 - w) * (1 + μ - μ * b) ^ q ≤
      (w * y₁ ^ p + (1 - w) * b ^ p) ^ (q / p) := by
  have hm0 : 0 < m := by omega
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hq : 1 < q := by linarith
  have hpq : p < q := by
    have : μ ≤ 1 / 2 := le_trans hμ1 (by rw [div_le_div_iff₀ hm1pos (by norm_num)]; linarith)
    linarith
  have hmμ : (m : ℝ) * μ ≤ 1 + μ := by
    have := mul_le_mul_of_nonneg_right hμ1 (le_of_lt hm1pos)
    rw [one_div_mul_cancel (ne_of_gt hm1pos)] at this; linarith
  set w₀ : ℝ := ((m : ℝ) - 1) / (m : ℝ)
  have hw₀_pos : 0 < w₀ := div_pos hm1pos hmpos
  have hw₀_1m : 1 - w₀ = 1 / (m : ℝ) := by dsimp only [w₀]; field_simp [ne_of_gt hmpos]; ring
  -- Helper: any mean-1 `w₀`-mixture `(y', b)` satisfies `w₀ (1+μ-μ y')^q + (1-w₀)(1+μ-μ b)^q ≤ (w₀ y'^p + (1-w₀) b^p)^(q/p)`
  have h_at_w₀ : ∀ y' : ℝ, 0 ≤ y' → w₀ * y' + (1 - w₀) * b = 1 →
      w₀ * (1 + μ - μ * y') ^ q + (1 - w₀) * (1 + μ - μ * b) ^ q ≤
        (w₀ * y' ^ p + (1 - w₀) * b ^ p) ^ (q / p) := by
    intro y' hy'0 hy'mean
    let i0 : Fin m := ⟨0, hm0⟩
    let f : Fin m → ℝ := fun i => if i = i0 then b else y'
    have hf_nn : ∀ i, 0 ≤ f i := fun i => by dsimp only [f]; split_ifs <;> linarith
    have hf_2v : IsTwoValued f := ⟨b, y', fun i => by dsimp only [f]; split_ifs <;> simp⟩
    have hf_avg : avg f = 1 := by
      unfold avg f
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      simp only [↓reduceIte]
      have hrest : ∑ i ∈ Finset.univ.erase i0, (if i = i0 then b else y') = ((m : ℝ) - 1) * y' := by
        have hc : ∑ i ∈ Finset.univ.erase i0, (if i = i0 then b else y') =
            ∑ _i ∈ Finset.univ.erase i0, y' :=
          Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
        rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hrest]
      rw [hw₀_1m] at hy'mean
      have : 1 / (m : ℝ) * (b + ((m : ℝ) - 1) * y') = w₀ * y' + 1 / (m : ℝ) * b := by
        dsimp only [w₀]; field_simp [ne_of_gt hmpos]; ring
      rw [this, hy'mean]
    have hmp_p : meanPow p f = w₀ * y' ^ p + (1 - w₀) * b ^ p := by
      unfold meanPow f
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      simp only [↓reduceIte]
      have hrest : ∑ i ∈ Finset.univ.erase i0, (if i = i0 then b else y') ^ p = ((m : ℝ) - 1) * y' ^ p := by
        have hc : ∑ i ∈ Finset.univ.erase i0, (if i = i0 then b else y') ^ p =
            ∑ _i ∈ Finset.univ.erase i0, y' ^ p :=
          Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
        rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hrest, hw₀_1m]; dsimp only [w₀]; field_simp [ne_of_gt hmpos]; ring
    have hmp_q : meanPow q (Tlam (-μ) f) = w₀ * (1 + μ - μ * y') ^ q + (1 - w₀) * (1 + μ - μ * b) ^ q := by
      unfold meanPow
      have hT : ∀ i, Tlam (-μ) f i = if i = i0 then 1 + μ - μ * b else 1 + μ - μ * y' := by
        intro i; unfold Tlam; rw [hf_avg]; dsimp only [f]; split_ifs <;> ring
      simp_rw [hT]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      simp only [↓reduceIte]
      have hrest : ∑ i ∈ Finset.univ.erase i0,
          (if i = i0 then 1 + μ - μ * b else 1 + μ - μ * y') ^ q =
          ((m : ℝ) - 1) * (1 + μ - μ * y') ^ q := by
        have hc : ∑ i ∈ Finset.univ.erase i0,
            (if i = i0 then 1 + μ - μ * b else 1 + μ - μ * y') ^ q =
            ∑ _i ∈ Finset.univ.erase i0, (1 + μ - μ * y') ^ q :=
          Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
        rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hrest, hw₀_1m]; dsimp only [w₀]; field_simp [ne_of_gt hmpos]; ring
    have hle := h2v f hf_nn hf_2v
    have hpow := Real.rpow_le_rpow (normR_nonneg (Tlam_nonneg (by omega) (by linarith) (by linarith) hf_nn))
      hle (by linarith : 0 ≤ q)
    rw [normR_rpow (by linarith) (Tlam_nonneg (by omega) (by linarith) (by linarith) hf_nn)] at hpow
    unfold normR at hpow
    rw [← Real.rpow_mul (meanPow_nonneg hf_nn), one_div_mul_eq_div, hmp_q, hmp_p] at hpow
    exact hpow
  -- Case `w = w₀` is immediate
  rcases eq_or_lt_of_le hw_le with rfl | hw_lt
  · exact h_at_w₀ y₁ hy₁0 hmean
  -- Case `0 < w < w₀`: define `y₁'` and `θ ∈ (0, 1)`
  have hw_lt1 : w < 1 := by
    have : w₀ < 1 := by dsimp only [w₀]; rw [div_lt_one hmpos]; linarith
    linarith
  set y₁' : ℝ := 1 - (1 - w₀) / w₀ * (b - 1)
  set θ : ℝ := w * (1 - w₀) / (w₀ * (1 - w))
  have hθ0 : 0 < θ := div_pos (mul_pos hw0 (by rw [hw₀_1m]; positivity)) (mul_pos hw₀_pos (by linarith))
  have hθ1 : θ < 1 := by
    dsimp only [θ]
    rw [div_lt_one (mul_pos hw₀_pos (by linarith))]
    nlinarith
  have hy₁'_combo : y₁' = θ * y₁ + (1 - θ) * 1 := by
    have h1my₁ : 1 - y₁ = (1 - w) / w * (b - 1) := by
      field_simp [ne_of_gt hw0]; linarith
    dsimp only [y₁', θ]
    have hy₁_eq : y₁ = 1 - (1 - w) / w * (b - 1) := by linarith
    rw [hy₁_eq]
    field_simp [ne_of_gt hw0, ne_of_gt hw₀_pos, show 1 - w ≠ 0 by linarith]
    ring
  have hy₁'_nonneg : 0 ≤ y₁' := by rw [hy₁'_combo]; nlinarith
  have hy₁'_mean : w₀ * y₁' + (1 - w₀) * b = 1 := by
    dsimp only [y₁']; field_simp [ne_of_gt hw₀_pos]; ring
  have hν₀ := h_at_w₀ y₁' hy₁'_nonneg hy₁'_mean
  set c : ℝ := w₀ * y₁' ^ p + (1 - w₀) * b ^ p
  have hc_ge1 : 1 ≤ c := by
    have hj := (convexOn_rpow (le_of_lt hp)).2 hy₁'_nonneg (by linarith : (0 : ℝ) ≤ b)
      (le_of_lt hw₀_pos) (by rw [hw₀_1m]; positivity) (by ring : w₀ + (1 - w₀) = 1)
    simp only [smul_eq_mul] at hj
    rw [hy₁'_mean, Real.one_rpow] at hj
    exact hj
  have hc_pos : 0 < c := by linarith
  -- Linearized functional `Ψ_c`
  let Ψ : ℝ → ℝ := fun x =>
    (1 + μ - μ * x) ^ q - (q / p) * c ^ (q / p - 1) * x ^ p + (q / p - 1) * c ^ (q / p)
  let Ψ' : ℝ → ℝ := fun x =>
    -(q * μ * (1 + μ - μ * x) ^ (q - 1)) - q * c ^ (q / p - 1) * x ^ (p - 1)
  -- Property 1: `E_{ν₀}[Ψ_c] ≤ 0`
  have hΨ_ν₀ : w₀ * Ψ y₁' + (1 - w₀) * Ψ b ≤ 0 := by
    have hid : w₀ * Ψ y₁' + (1 - w₀) * Ψ b =
        (w₀ * (1 + μ - μ * y₁') ^ q + (1 - w₀) * (1 + μ - μ * b) ^ q) - c ^ (q / p) := by
      have hc_mul : c ^ (q / p - 1) * c = c ^ (q / p) := by
        rw [← Real.rpow_add_one (ne_of_gt hc_pos)]; congr 1; ring
      dsimp only [Ψ]
      calc w₀ * ((1 + μ - μ * y₁') ^ q - q / p * c ^ (q / p - 1) * y₁' ^ p + (q / p - 1) * c ^ (q / p)) +
            (1 - w₀) * ((1 + μ - μ * b) ^ q - q / p * c ^ (q / p - 1) * b ^ p + (q / p - 1) * c ^ (q / p))
          = (w₀ * (1 + μ - μ * y₁') ^ q + (1 - w₀) * (1 + μ - μ * b) ^ q) -
            (q / p) * (c ^ (q / p - 1) * c) + (q / p - 1) * c ^ (q / p) := by dsimp only [c]; ring
        _ = (w₀ * (1 + μ - μ * y₁') ^ q + (1 - w₀) * (1 + μ - μ * b) ^ q) - c ^ (q / p) := by
            rw [hc_mul]; ring
    rw [hid]; linarith
  -- Property 2: `Ψ_c(1) ≥ 0`
  have hΨ_1 : 0 ≤ Ψ 1 := by
    have htan := rpow_tangent_le (α := q / p) (c := c) (s := 1)
      ((one_le_div (by linarith)).mpr (le_of_lt hpq)) hc_pos zero_le_one
    rw [Real.one_rpow] at htan
    have hΨ1_eq : Ψ 1 = 1 - (q / p) * c ^ (q / p - 1) + (q / p - 1) * c ^ (q / p) := by
      dsimp only [Ψ]; simp
    have hc_mul : c ^ (q / p - 1) * c = c ^ (q / p) := by
      rw [← Real.rpow_add_one (ne_of_gt hc_pos)]; congr 1; ring
    have hrew : c ^ (q / p) + q / p * c ^ (q / p - 1) * (1 - c) =
        q / p * c ^ (q / p - 1) - (q / p - 1) * c ^ (q / p) := by
      calc c ^ (q / p) + q / p * c ^ (q / p - 1) * (1 - c)
          = c ^ (q / p) + q / p * c ^ (q / p - 1) - q / p * (c ^ (q / p - 1) * c) := by ring
        _ = q / p * c ^ (q / p - 1) - (q / p - 1) * c ^ (q / p) := by rw [hc_mul]; ring
    linarith
  -- Property 3: `Ψ_c` is concave on `[0, 1]` (via `Ψ'' ≤ 0` on `(0, 1)`)
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 1) := by
    dsimp only [Ψ]
    refine (((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
      fun _ => Or.inr (by linarith)).sub (continuous_const.mul
      (continuous_id.rpow_const fun _ => Or.inr (by linarith)))).add continuous_const |>.continuousOn
  have hΨ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Ψ (Ψ' x) x := fun x hx => by
    have hu : 0 < 1 + μ - μ * x := by nlinarith [hx.2]
    have hl : HasDerivAt (fun t : ℝ => 1 + μ - μ * t) (-μ) x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul μ).const_sub (1 + μ)
    have h1 := hl.rpow_const (p := q) (Or.inl (ne_of_gt hu))
    have h2 := ((hasDerivAt_id x).rpow_const (p := p) (Or.inl (ne_of_gt hx.1))).const_mul
      ((q / p) * c ^ (q / p - 1))
    have htot := (h1.fun_sub h2).add_const ((q / p - 1) * c ^ (q / p))
    have heq : -μ * q * (1 + μ - μ * x) ^ (q - 1) -
        q / p * c ^ (q / p - 1) * (1 * p * id x ^ (p - 1)) = Ψ' x := by
      dsimp only [Ψ', id_eq]; field_simp [show p ≠ 0 by linarith]
    rw [heq] at htot; exact htot
  have hprod_le1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (1 + μ - μ * x) ^ (q - 2) * x ^ (2 - p) ≤ 1 :=
    neg_corr_prod_le_one hμ0 hp hp_lt hq2 hspec
  have hΨ'_anti : AntitoneOn Ψ' (Set.Ioo 0 1) := by
    have hd_Ψ' : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt Ψ' (q * (q - 1) * μ ^ 2 * (1 + μ - μ * x) ^ (q - 2) -
          q * (p - 1) * c ^ (q / p - 1) * x ^ (p - 2)) x := by
      intro x hx
      have hu : 0 < 1 + μ - μ * x := by nlinarith [hx.2]
      have hl : HasDerivAt (fun t : ℝ => 1 + μ - μ * t) (-μ) x := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul μ).const_sub (1 + μ)
      have h1 := ((hl.rpow_const (p := q - 1) (Or.inl (ne_of_gt hu))).const_mul (q * μ)).fun_neg
      have h2 := ((hasDerivAt_id x).rpow_const (p := p - 1) (Or.inl (ne_of_gt hx.1))).const_mul
        (q * c ^ (q / p - 1))
      have hsub := h1.fun_sub h2
      have heq : -(q * μ * (-μ * (q - 1) * (1 + μ - μ * x) ^ (q - 1 - 1))) -
          q * c ^ (q / p - 1) * (1 * (p - 1) * id x ^ (p - 1 - 1)) =
          q * (q - 1) * μ ^ 2 * (1 + μ - μ * x) ^ (q - 2) -
          q * (p - 1) * c ^ (q / p - 1) * x ^ (p - 2) := by
        simp only [id_eq]
        rw [show q - 1 - 1 = q - 2 by ring, show p - 1 - 1 = p - 2 by ring]; ring
      rw [heq] at hsub; exact hsub
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
      (fun x hx => (hd_Ψ' x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [interior_Ioo] at hx; exact (hd_Ψ' x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ioo] at hx
        rw [(hd_Ψ' x hx).deriv]
        have hxmul : x ^ (p - 2) * x ^ (2 - p) = 1 := by
          rw [← Real.rpow_add hx.1]; simp
        have hfac : q * (q - 1) * μ ^ 2 * (1 + μ - μ * x) ^ (q - 2) -
            q * (p - 1) * c ^ (q / p - 1) * x ^ (p - 2) =
            q * x ^ (p - 2) * ((q - 1) * μ ^ 2 * ((1 + μ - μ * x) ^ (q - 2) * x ^ (2 - p)) -
              (p - 1) * c ^ (q / p - 1)) := by
          have h1 : q * x ^ (p - 2) * ((q - 1) * μ ^ 2 * ((1 + μ - μ * x) ^ (q - 2) * x ^ (2 - p))) =
              q * (q - 1) * μ ^ 2 * (1 + μ - μ * x) ^ (q - 2) := by
            calc q * x ^ (p - 2) * ((q - 1) * μ ^ 2 * ((1 + μ - μ * x) ^ (q - 2) * x ^ (2 - p)))
                = q * (q - 1) * μ ^ 2 * (1 + μ - μ * x) ^ (q - 2) * (x ^ (p - 2) * x ^ (2 - p)) := by ring
              _ = q * (q - 1) * μ ^ 2 * (1 + μ - μ * x) ^ (q - 2) := by rw [hxmul, mul_one]
          linarith
        rw [hfac]
        have hc_pow : 1 ≤ c ^ (q / p - 1) :=
          Real.one_le_rpow hc_ge1 (by rw [sub_nonneg, one_le_div (by linarith)]; linarith)
        have hbrack : (q - 1) * μ ^ 2 * ((1 + μ - μ * x) ^ (q - 2) * x ^ (2 - p)) -
            (p - 1) * c ^ (q / p - 1) ≤ 0 := by
          have h1 : (q - 1) * μ ^ 2 * ((1 + μ - μ * x) ^ (q - 2) * x ^ (2 - p)) ≤ (q - 1) * μ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (hprod_le1 x hx) (by positivity)
          have h2 : (p - 1) * 1 ≤ (p - 1) * c ^ (q / p - 1) :=
            mul_le_mul_of_nonneg_left hc_pow (by linarith)
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt hx.1) _)) hbrack)
  -- Apply concavity on `[0, 1]` to `y₁' = θ y₁ + (1 - θ) * 1`
  have hconc := concave_combo_of_deriv_antitone hΨ_cont hΨ_deriv hΨ'_anti hy₁0 hy₁1 hθ0 hθ1
  rw [← hy₁'_combo] at hconc
  have hΨ_y₁' : θ * Ψ y₁ ≤ Ψ y₁' := by
    have hterm : 0 ≤ (1 - θ) * Ψ 1 := mul_nonneg (by linarith) hΨ_1
    linarith
  have hw₀θ : w₀ * θ = (1 - w₀) / (1 - w) * w := by
    dsimp only [θ]; field_simp [ne_of_gt hw₀_pos, show 1 - w ≠ 0 by linarith]
  have hΨ_ν : (1 - w₀) / (1 - w) * (w * Ψ y₁ + (1 - w) * Ψ b) ≤ 0 := by
    have heq : (1 - w₀) / (1 - w) * (w * Ψ y₁ + (1 - w) * Ψ b) =
        w₀ * (θ * Ψ y₁) + (1 - w₀) * Ψ b := by
      have h1 : (1 - w₀) / (1 - w) * (1 - w) = 1 - w₀ := div_mul_cancel₀ _ (by linarith)
      calc (1 - w₀) / (1 - w) * (w * Ψ y₁ + (1 - w) * Ψ b)
          = ((1 - w₀) / (1 - w) * w) * Ψ y₁ + ((1 - w₀) / (1 - w) * (1 - w)) * Ψ b := by ring
        _ = (w₀ * θ) * Ψ y₁ + (1 - w₀) * Ψ b := by rw [hw₀θ, h1]
        _ = w₀ * (θ * Ψ y₁) + (1 - w₀) * Ψ b := by ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hΨ_y₁' (le_of_lt hw₀_pos)
    linarith
  have hΨ_ν' : w * Ψ y₁ + (1 - w) * Ψ b ≤ 0 :=
    nonpos_of_mul_nonpos_right hΨ_ν (div_pos (by rw [hw₀_1m]; positivity) (by linarith))
  -- Apply tangent-line lower bound of `s ↦ s ^ (q / p)` at `c`
  set s := w * y₁ ^ p + (1 - w) * b ^ p
  have hs_nn : 0 ≤ s := add_nonneg (mul_nonneg (le_of_lt hw0) (Real.rpow_nonneg hy₁0 p))
    (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) p))
  have htan := rpow_tangent_le (α := q / p) (c := c) (s := s)
    ((one_le_div (by linarith)).mpr (le_of_lt hpq)) hc_pos hs_nn
  have hc_mul : c ^ (q / p - 1) * c = c ^ (q / p) := by
    rw [← Real.rpow_add_one (ne_of_gt hc_pos)]; congr 1; ring
  have hrew_tan : c ^ (q / p) + q / p * c ^ (q / p - 1) * (s - c) =
      q / p * c ^ (q / p - 1) * s - (q / p - 1) * c ^ (q / p) := by
    calc c ^ (q / p) + q / p * c ^ (q / p - 1) * (s - c)
        = c ^ (q / p) + q / p * c ^ (q / p - 1) * s - q / p * (c ^ (q / p - 1) * c) := by ring
      _ = q / p * c ^ (q / p - 1) * s - (q / p - 1) * c ^ (q / p) := by rw [hc_mul]; ring
  have hrew_Ψ : w * Ψ y₁ + (1 - w) * Ψ b =
      (w * (1 + μ - μ * y₁) ^ q + (1 - w) * (1 + μ - μ * b) ^ q) -
      (q / p * c ^ (q / p - 1) * s - (q / p - 1) * c ^ (q / p)) := by
    dsimp only [Ψ, s]; ring
  linarith

set_option maxHeartbeats 1600000 in
/-- **Lower Corner Theorem (`λ = -μ < 0`, `1 < p < 1 + μ`, `2 < q`):**
    Two-valued testing implies `‖T_{-μ} f‖_q ≤ ‖f‖_p` for all `f ≥ 0`. -/
private lemma opnorm_le_one_lower_corner {m : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1))
    (hp : 1 < p) (hp_lt : p < 1 + μ) (hq2 : 2 < q)
    (h2v : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → IsTwoValued f → normR q (Tlam (-μ) f) ≤ normR p f) :
    ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → normR q (Tlam (-μ) f) ≤ normR p f := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hμ_half : μ ≤ 1 / 2 := le_trans hμ1 (by rw [div_le_div_iff₀ hm1pos (by norm_num)]; linarith)
  have hq : 1 < q := by linarith
  have hpq : p < q := by linarith
  have hspec : (q - 1) * μ ^ 2 ≤ p - 1 := spectral_bound_of_twoValued hm hμ0 hμ1 hp hpq h2v
  have hmμ : (m : ℝ) * μ ≤ 1 + μ := by
    have := mul_le_mul_of_nonneg_right hμ1 (le_of_lt hm1pos)
    rw [one_div_mul_cancel (ne_of_gt hm1pos)] at this; linarith
  obtain ⟨zstar, hzstar_mem, hzstar_max⟩ := exists_max_mixF hm hμ0 hμ1 hp hq
  -- Prove `mixF m μ p q zstar ≤ 1` by contradiction
  have hM_le1 : mixF m μ p q zstar ≤ 1 := by
    by_contra hM_gt1
    push Not at hM_gt1
    rcases zstar with ⟨b, y, w⟩
    obtain ⟨hC_ge1, hB_ge1⟩ := one_le_mixC_and_mixB hm hμ0 hμ1 hp hq hzstar_mem
    obtain ⟨hb1, hbm, hy0, hyb, hw0, hw1, hmean⟩ := hzstar_mem
    dsimp only at hb1 hbm hy0 hyb hw0 hw1 hmean
    set B := mixB m μ q (b, y, w)
    set C := mixC m p (b, y, w)
    have hB_pos : 0 < B := by linarith
    have hC_pos : 0 < C := by linarith
    -- Strict interiority `1 < b < m`
    have hb_gt1 : 1 < b := by
      rcases eq_or_lt_of_le hb1 with rfl | hlt
      · exfalso
        have hmean1 : ∑ j : Fin 3, w j * (1 - y j) = 0 := by
          have h1 : ∑ j : Fin 3, w j * (1 - y j) = (∑ j : Fin 3, w j) - ∑ j : Fin 3, w j * y j := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
          rw [h1, hw1, hmean, div_self (ne_of_gt hm1pos), sub_self]
        have hy_eq1 : ∀ j : Fin 3, w j > 0 → y j = 1 := by
          intro j hj
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
            mul_nonneg (hw0 i) (by linarith [hyb i])).mp hmean1 j (Finset.mem_univ j)
          have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hj)
          linarith
        have hB1 : B = 1 := by
          dsimp only [B]; unfold mixB; dsimp only
          have hs : ∑ j : Fin 3, w j * (1 + μ - μ * y j) ^ q = 1 := by
            have hc : ∑ j : Fin 3, w j * (1 + μ - μ * y j) ^ q = ∑ j : Fin 3, w j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rcases (hw0 j).eq_or_lt with hj0 | hjpos
              · rw [← hj0]; simp
              · rw [hy_eq1 j hjpos, show 1 + μ - μ * 1 = 1 by ring, Real.one_rpow, mul_one]
            rw [hc, hw1]
          rw [hs, show 1 + μ - μ * 1 = 1 by ring, Real.one_rpow]
          field_simp [ne_of_gt hmpos]; ring
        have hC1 : C = 1 := by
          dsimp only [C]; unfold mixC; dsimp only
          have hs : ∑ j : Fin 3, w j * (y j) ^ p = 1 := by
            have hc : ∑ j : Fin 3, w j * (y j) ^ p = ∑ j : Fin 3, w j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rcases (hw0 j).eq_or_lt with hj0 | hjpos
              · rw [← hj0]; simp
              · rw [hy_eq1 j hjpos, Real.one_rpow, mul_one]
            rw [hc, hw1]
          rw [hs, Real.one_rpow]; field_simp [ne_of_gt hmpos]; ring
        have hF1 : mixF m μ p q (1, y, w) = 1 := by
          unfold mixF; change B ^ (1 / q) / C ^ (1 / p) = 1; rw [hB1, hC1]; simp
        linarith
      · exact hlt
    have hb_ltm : b < (m : ℝ) := by
      rcases eq_or_lt_of_le hbm with rfl | hlt
      · exfalso
        have hmean0 : ∑ j : Fin 3, w j * y j = 0 := by rw [hmean]; simp
        have hy_eq0 : ∀ j : Fin 3, w j > 0 → y j = 0 := by
          intro j hj
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
            mul_nonneg (hw0 i) (hy0 i)).mp hmean0 j (Finset.mem_univ j)
          exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hj)
        let i0 : Fin m := ⟨0, hm0⟩
        let f : Fin m → ℝ := fun i => if i = i0 then (m : ℝ) else 0
        have hf_nn : ∀ i, 0 ≤ f i := fun i => by dsimp only [f]; split_ifs <;> linarith
        have hf_2v : IsTwoValued f := ⟨(m : ℝ), 0, fun i => by dsimp only [f]; split_ifs <;> simp⟩
        have hf_avg : avg f = 1 := by
          unfold avg f; simp [ne_of_gt hmpos]
        have hC_eq : C = meanPow p f := by
          dsimp only [C]; unfold mixC meanPow f; dsimp only
          have hs : ∑ j : Fin 3, w j * (y j) ^ p = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            rcases (hw0 j).eq_or_lt with hj0 | hjpos
            · rw [← hj0, zero_mul]
            · rw [hy_eq0 j hjpos, Real.zero_rpow (by linarith), mul_zero]
          have hsf : ∑ i : Fin m, (if i = i0 then (m : ℝ) else 0) ^ p = (m : ℝ) ^ p := by
            have : ∀ i : Fin m, (if i = i0 then (m : ℝ) else 0) ^ p = if i = i0 then (m : ℝ) ^ p else 0 := by
              intro i; split_ifs
              · rfl
              · exact Real.zero_rpow (by linarith)
            simp [this]
          rw [hs, hsf]; ring
        have hB_eq : B = meanPow q (Tlam (-μ) f) := by
          dsimp only [B]; unfold mixB meanPow; dsimp only
          have hs : ∑ j : Fin 3, w j * (1 + μ - μ * y j) ^ q = (1 + μ) ^ q := by
            have hc : ∑ j : Fin 3, w j * (1 + μ - μ * y j) ^ q = ∑ j : Fin 3, w j * (1 + μ) ^ q := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rcases (hw0 j).eq_or_lt with hj0 | hjpos
              · rw [← hj0]; simp
              · rw [hy_eq0 j hjpos]; ring_nf
            rw [hc, ← Finset.sum_mul, hw1, one_mul]
          have hT : ∀ i, Tlam (-μ) f i = if i = i0 then 1 + μ - μ * (m : ℝ) else 1 + μ := by
            intro i; unfold Tlam; rw [hf_avg]; dsimp only [f]; split_ifs <;> ring
          simp_rw [hT]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
          simp only [↓reduceIte]
          have hrest : ∑ i ∈ Finset.univ.erase i0,
              (if i = i0 then 1 + μ - μ * (m : ℝ) else 1 + μ) ^ q = ((m : ℝ) - 1) * (1 + μ) ^ q := by
            have hc : ∑ i ∈ Finset.univ.erase i0,
                (if i = i0 then 1 + μ - μ * (m : ℝ) else 1 + μ) ^ q =
                ∑ _i ∈ Finset.univ.erase i0, (1 + μ) ^ q :=
              Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
            rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          rw [hs, hrest]; field_simp [ne_of_gt hmpos]
        have hle := h2v f hf_nn hf_2v
        have hF_le : mixF m μ p q ((m : ℝ), y, w) ≤ 1 := by
          unfold mixF; change B ^ (1 / q) / C ^ (1 / p) ≤ 1
          rw [hB_eq, hC_eq]
          have hden : 0 < (meanPow p f) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith [hC_eq]) _
          exact (div_le_one hden).mpr hle
        linarith
      · exact hlt
    -- `xbar ∈ (0, 1) ⊂ (0, b)` and `1 + μ - μ x > 0` on `[0, b]`
    set xbar : ℝ := ((m : ℝ) - b) / ((m : ℝ) - 1)
    have hxbar_pos : 0 < xbar := div_pos (by linarith) hm1pos
    have hxbar_lt1 : xbar < 1 := (div_lt_one hm1pos).mpr (by linarith)
    have hxbar_ltb : xbar < b := lt_trans hxbar_lt1 hb_gt1
    have hu_pos : ∀ x : ℝ, x ≤ b → 0 < 1 + μ - μ * x := fun x hx => by nlinarith
    -- First-order functional `φ(x) = (1 + μ - μ x)^q / (q B) - x^p / (p C)`
    let φ : ℝ → ℝ := fun x => (1 + μ - μ * x) ^ q / (q * B) - x ^ p / (p * C)
    set Φstar : ℝ := ∑ j : Fin 3, w j * φ (y j)
    -- Every 2-point mixture on `[0, b]` with mean `xbar` has `E[φ] ≤ Φstar`
    have h2pt_opt : ∀ z₁ z₂ s₁ s₂ : ℝ, 0 ≤ z₁ → z₁ ≤ b → 0 ≤ z₂ → z₂ ≤ b →
        0 ≤ s₁ → 0 ≤ s₂ → s₁ + s₂ = 1 → s₁ * z₁ + s₂ * z₂ = xbar →
        s₁ * φ z₁ + s₂ * φ z₂ ≤ Φstar := by
      intro z₁ z₂ s₁ s₂ hz₁0 hz₁b hz₂0 hz₂b hs₁ hs₂ hs12 hsmean
      by_contra hgt
      push Not at hgt
      -- 5-point mixture `(1 - ε) * (y, w) + ε * (z₁, z₂; s₁, s₂)`
      let y5 : Fin 5 → ℝ := ![y 0, y 1, y 2, z₁, z₂]
      let w5 : ℝ → Fin 5 → ℝ := fun ε =>
        ![(1 - ε) * w 0, (1 - ε) * w 1, (1 - ε) * w 2, ε * s₁, ε * s₂]
      let B5 : ℝ → ℝ := fun ε =>
        (1 / (m : ℝ)) * (1 + μ - μ * b) ^ q +
        (((m : ℝ) - 1) / (m : ℝ)) * ∑ i : Fin 5, w5 ε i * (1 + μ - μ * y5 i) ^ q
      let C5 : ℝ → ℝ := fun ε =>
        (1 / (m : ℝ)) * b ^ p +
        (((m : ℝ) - 1) / (m : ℝ)) * ∑ i : Fin 5, w5 ε i * (y5 i) ^ p
      let G5 : ℝ → ℝ := fun ε => (1 / q) * Real.log (B5 ε) - (1 / p) * Real.log (C5 ε)
      have hB5_eq : ∀ ε, B5 ε = B + ε * ((((m : ℝ) - 1) / (m : ℝ)) *
          ((s₁ * (1 + μ - μ * z₁) ^ q + s₂ * (1 + μ - μ * z₂) ^ q) -
            ∑ j : Fin 3, w j * (1 + μ - μ * y j) ^ q)) := by
        intro ε
        dsimp only [B5, B]; unfold mixB
        rw [Fin.sum_univ_five, Fin.sum_univ_three]
        simp only [y5, w5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      have hC5_eq : ∀ ε, C5 ε = C + ε * ((((m : ℝ) - 1) / (m : ℝ)) *
          ((s₁ * z₁ ^ p + s₂ * z₂ ^ p) - ∑ j : Fin 3, w j * (y j) ^ p)) := by
        intro ε
        dsimp only [C5, C]; unfold mixC
        rw [Fin.sum_univ_five, Fin.sum_univ_three]
        simp only [y5, w5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      have hd_G5 : HasDerivAt G5 ((((m : ℝ) - 1) / (m : ℝ)) * (s₁ * φ z₁ + s₂ * φ z₂ - Φstar)) 0 := by
        set dB := (((m : ℝ) - 1) / (m : ℝ)) *
          ((s₁ * (1 + μ - μ * z₁) ^ q + s₂ * (1 + μ - μ * z₂) ^ q) -
            ∑ j : Fin 3, w j * (1 + μ - μ * y j) ^ q)
        set dC := (((m : ℝ) - 1) / (m : ℝ)) *
          ((s₁ * z₁ ^ p + s₂ * z₂ ^ p) - ∑ j : Fin 3, w j * (y j) ^ p)
        have hB5d : HasDerivAt B5 dB 0 := by
          have h : HasDerivAt (fun ε : ℝ => B + ε * dB) dB 0 := by
            simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const dB).const_add B
          exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hB5_eq)
        have hC5d : HasDerivAt C5 dC 0 := by
          have h : HasDerivAt (fun ε : ℝ => C + ε * dC) dC 0 := by
            simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const dC).const_add C
          exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hC5_eq)
        have hB50 : B5 0 = B := by rw [hB5_eq 0]; ring
        have hC50 : C5 0 = C := by rw [hC5_eq 0]; ring
        have hsub := ((hB5d.log (by rw [hB50]; exact ne_of_gt hB_pos)).const_mul (1 / q)).sub
          ((hC5d.log (by rw [hC50]; exact ne_of_gt hC_pos)).const_mul (1 / p))
        rw [hB50, hC50] at hsub
        have heq : 1 / q * (dB / B) - 1 / p * (dC / C) =
            ((m : ℝ) - 1) / (m : ℝ) * (s₁ * φ z₁ + s₂ * φ z₂ - Φstar) := by
          dsimp only [dB, dC, Φstar, φ]
          rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
          field_simp [show p ≠ 0 by linarith, show q ≠ 0 by linarith, ne_of_gt hB_pos, ne_of_gt hC_pos]
          ring
        rw [heq] at hsub; exact hsub
      -- `G5 ε ≤ G5 0` for `ε ∈ [0, 1]`
      have hG5_le : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → G5 ε ≤ G5 0 := by
        intro ε hε0 hε1
        have hle := finite_mix_le_max_Km hm hμ0 hμ1 hp hq hzstar_max hb1 hbm y5 (w5 ε)
          (fun i => by fin_cases i <;> simp [y5, hy0, hz₁0, hz₂0])
          (fun i => by fin_cases i <;> simp [y5, hyb, hz₁b, hz₂b])
          (fun i => by
            fin_cases i
            · exact mul_nonneg (by linarith) (hw0 0)
            · exact mul_nonneg (by linarith) (hw0 1)
            · exact mul_nonneg (by linarith) (hw0 2)
            · exact mul_nonneg hε0 hs₁
            · exact mul_nonneg hε0 hs₂)
          (by
            rw [Fin.sum_univ_five]
            have hw1' : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
            simp only [w5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have hrew : (1 - ε) * w 0 + (1 - ε) * w 1 + (1 - ε) * w 2 + ε * s₁ + ε * s₂ =
                (1 - ε) * (w 0 + w 1 + w 2) + ε * (s₁ + s₂) := by ring
            rw [hrew, hw1', hs12]; ring)
          (by
            rw [Fin.sum_univ_five]
            have hmean' : w 0 * y 0 + w 1 * y 1 + w 2 * y 2 = xbar := by
              simpa [Fin.sum_univ_three, xbar] using hmean
            simp only [y5, w5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have hrew : (1 - ε) * w 0 * y 0 + (1 - ε) * w 1 * y 1 + (1 - ε) * w 2 * y 2 +
                ε * s₁ * z₁ + ε * s₂ * z₂ =
                (1 - ε) * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2) + ε * (s₁ * z₁ + s₂ * z₂) := by ring
            rw [hrew, hmean', hsmean]; dsimp only [xbar]; ring)
        have hB5_pos : 0 < B5 ε := by
          dsimp only [B5]
          have h1 : 0 < (1 / (m : ℝ)) * (1 + μ - μ * b) ^ q :=
            mul_pos (by positivity) (Real.rpow_pos_of_pos (hu_pos b le_rfl) _)
          have h2 : 0 ≤ (((m : ℝ) - 1) / (m : ℝ)) * ∑ i : Fin 5, w5 ε i * (1 + μ - μ * y5 i) ^ q :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
              mul_nonneg (by
                fin_cases i
                · exact mul_nonneg (by linarith) (hw0 0)
                · exact mul_nonneg (by linarith) (hw0 1)
                · exact mul_nonneg (by linarith) (hw0 2)
                · exact mul_nonneg hε0 hs₁
                · exact mul_nonneg hε0 hs₂)
                (Real.rpow_nonneg (le_of_lt (hu_pos (y5 i) (by fin_cases i <;> simp [y5, hyb, hz₁b, hz₂b]))) _))
          linarith
        have hC5_pos : 0 < C5 ε := by
          dsimp only [C5]
          have h1 : 0 < (1 / (m : ℝ)) * b ^ p :=
            mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) _)
          have h2 : 0 ≤ (((m : ℝ) - 1) / (m : ℝ)) * ∑ i : Fin 5, w5 ε i * (y5 i) ^ p :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
              mul_nonneg (by
                fin_cases i
                · exact mul_nonneg (by linarith) (hw0 0)
                · exact mul_nonneg (by linarith) (hw0 1)
                · exact mul_nonneg (by linarith) (hw0 2)
                · exact mul_nonneg hε0 hs₁
                · exact mul_nonneg hε0 hs₂)
                (Real.rpow_nonneg (by fin_cases i <;> simp [y5, hy0, hz₁0, hz₂0]) _))
          linarith
        have hlog := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hB5_pos _) (Real.rpow_pos_of_pos hC5_pos _)) hle
        rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hB5_pos _)) (ne_of_gt (Real.rpow_pos_of_pos hC5_pos _)),
          Real.log_rpow hB5_pos, Real.log_rpow hC5_pos] at hlog
        unfold mixF at hlog
        rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hB_pos _)) (ne_of_gt (Real.rpow_pos_of_pos hC_pos _)),
          Real.log_rpow hB_pos, Real.log_rpow hC_pos] at hlog
        have hB50 : B5 0 = B := by rw [hB5_eq 0]; ring
        have hC50 : C5 0 = C := by rw [hC5_eq 0]; ring
        dsimp only [G5]; rw [hB50, hC50]; exact hlog
      -- Contradict positive derivative at `0`
      have hd_pos : 0 < ((m : ℝ) - 1) / (m : ℝ) * (s₁ * φ z₁ + s₂ * φ z₂ - Φstar) :=
        mul_pos (by positivity) (by linarith)
      have htend : Filter.Tendsto (slope G5 0) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds (((m : ℝ) - 1) / (m : ℝ) * (s₁ * φ z₁ + s₂ * φ z₂ - Φstar))) := by
        have h := hasDerivWithinAt_iff_tendsto_slope.mp (hd_G5.hasDerivWithinAt (s := Set.Ici 0))
        have hdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
        rwa [hdiff] at h
      have hev1 : {ε : ℝ | 0 < slope G5 0 ε} ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        htend (lt_mem_nhds hd_pos)
      obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev1
      set ε := min (δ / 2) (1 / 2)
      have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
      have hε1 : ε ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
      have hdist : ε ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hslope : 0 < slope G5 0 ε := hδ ⟨hdist, hε0⟩
      rw [slope_def_field, sub_zero] at hslope
      have := hG5_le ε (le_of_lt hε0) hε1
      have hdiv : (G5 ε - G5 0) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hε0)
      linarith
    -- Explicit supporting affine line via `sSup`
    let SR : Set ℝ := {r | ∃ z₂ : ℝ, xbar < z₂ ∧ z₂ ≤ b ∧ r = (φ z₂ - Φstar) / (z₂ - xbar)}
    have hSR_nonempty : SR.Nonempty := ⟨(φ b - Φstar) / (b - xbar), b, hxbar_ltb, le_rfl, rfl⟩
    have hSR_ub : ∀ z₁ : ℝ, 0 ≤ z₁ → z₁ < xbar → ∀ r ∈ SR, r ≤ (Φstar - φ z₁) / (xbar - z₁) := by
      intro z₁ hz₁0 hz₁x
      rintro r ⟨z₂, hxbar_z₂, hz₂b, rfl⟩
      have hden : 0 < z₂ - z₁ := by linarith
      set s₁ := (z₂ - xbar) / (z₂ - z₁)
      set s₂ := (xbar - z₁) / (z₂ - z₁)
      have hs12 : s₁ + s₂ = 1 := by dsimp only [s₁, s₂]; field_simp [ne_of_gt hden]; ring
      have hsmean : s₁ * z₁ + s₂ * z₂ = xbar := by dsimp only [s₁, s₂]; field_simp [ne_of_gt hden]; ring
      have hopt := h2pt_opt z₁ z₂ s₁ s₂ hz₁0 (by linarith) (by linarith) hz₂b
        (div_nonneg (by linarith) (le_of_lt hden)) (div_nonneg (by linarith) (le_of_lt hden)) hs12 hsmean
      rw [div_le_div_iff₀ (by linarith : 0 < z₂ - xbar) (by linarith : 0 < xbar - z₁)]
      have hmul := mul_le_mul_of_nonneg_right hopt (le_of_lt hden)
      have hlhs : (s₁ * φ z₁ + s₂ * φ z₂) * (z₂ - z₁) = (z₂ - xbar) * φ z₁ + (xbar - z₁) * φ z₂ := by
        dsimp only [s₁, s₂]; field_simp [ne_of_gt hden]
      linarith
    have hSR_bdd : BddAbove SR := ⟨(Φstar - φ 0) / (xbar - 0), hSR_ub 0 le_rfl hxbar_pos⟩
    set α₁ : ℝ := sSup SR
    let L : ℝ → ℝ := fun x => φ x - Φstar - α₁ * (x - xbar)
    have hL_nonpos : ∀ x : ℝ, 0 ≤ x → x ≤ b → L x ≤ 0 := by
      intro x hx0 hxb
      rcases lt_trichotomy x xbar with hlt | rfl | hgt
      · have hle : α₁ ≤ (Φstar - φ x) / (xbar - x) := csSup_le hSR_nonempty (hSR_ub x hx0 hlt)
        have hmul := (le_div_iff₀ (by linarith : 0 < xbar - x)).mp hle
        dsimp only [L]; linarith
      · have hopt := h2pt_opt xbar xbar 1 0 (le_of_lt hxbar_pos) (le_of_lt hxbar_ltb)
          (le_of_lt hxbar_pos) (le_of_lt hxbar_ltb) zero_le_one le_rfl (by norm_num) (by ring)
        dsimp only [L]; linarith
      · have hmem : (φ x - Φstar) / (x - xbar) ∈ SR := ⟨x, hgt, hxb, rfl⟩
        have hle : (φ x - Φstar) / (x - xbar) ≤ α₁ := le_csSup hSR_bdd hmem
        have hmul := (div_le_iff₀ (by linarith : 0 < x - xbar)).mp hle
        dsimp only [L]; linarith
    have hL_support : ∀ j : Fin 3, 0 < w j → L (y j) = 0 := by
      have hsum_L : ∑ j : Fin 3, w j * L (y j) = 0 := by
        dsimp only [L]
        have hrew : ∀ j : Fin 3, w j * (φ (y j) - Φstar - α₁ * (y j - xbar)) =
            w j * φ (y j) - Φstar * w j - α₁ * (w j * y j) + α₁ * xbar * w j := fun j => by ring
        simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hw1, hmean]; dsimp only [Φstar, xbar]; ring
      intro j hj
      have hneg_sum : ∑ i : Fin 3, w i * (-L (y i)) = 0 := by
        have : ∑ i : Fin 3, w i * (-L (y i)) = -(∑ i : Fin 3, w i * L (y i)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, hsum_L, neg_zero]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hw0 i) (neg_nonneg.mpr (hL_nonpos (y i) (hy0 i) (hyb i)))).mp
        hneg_sum j (Finset.mem_univ j)
      have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hj)
      linarith
    -- Derivatives of `L` on `(0, b]`
    let L' : ℝ → ℝ := fun x => -(μ * (1 + μ - μ * x) ^ (q - 1) / B) - x ^ (p - 1) / C - α₁
    let L'' : ℝ → ℝ := fun x =>
      μ ^ 2 * (q - 1) * (1 + μ - μ * x) ^ (q - 2) / B - (p - 1) * x ^ (p - 2) / C
    have hL_cont : ContinuousOn L (Set.Icc 0 b) := by
      dsimp only [L, φ]
      refine (((((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
        fun _ => Or.inr (by linarith)).div_const (q * B)).sub
        ((continuous_id.rpow_const fun _ => Or.inr (by linarith)).div_const (p * C))).sub
        continuous_const).sub (continuous_const.mul (continuous_id.sub continuous_const)) |>.continuousOn
    have hd_L : ∀ x ∈ Set.Ioc (0 : ℝ) b, HasDerivAt L (L' x) x := fun x hx => by
      have hu := hu_pos x hx.2
      have hl : HasDerivAt (fun t : ℝ => 1 + μ - μ * t) (-μ) x := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul μ).const_sub (1 + μ)
      have h1 := (hl.rpow_const (p := q) (Or.inl (ne_of_gt hu))).div_const (q * B)
      have h2 := ((hasDerivAt_id x).rpow_const (p := p) (Or.inl (ne_of_gt hx.1))).div_const (p * C)
      have h3 : HasDerivAt (fun t : ℝ => α₁ * (t - xbar)) α₁ x := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id x).sub_const xbar).const_mul α₁
      have htot := ((h1.fun_sub h2).sub_const Φstar).fun_sub h3
      have heq : -μ * q * (1 + μ - μ * x) ^ (q - 1) / (q * B) -
          1 * p * id x ^ (p - 1) / (p * C) - α₁ = L' x := by
        dsimp only [L', id_eq]
        field_simp [show p ≠ 0 by linarith, show q ≠ 0 by linarith, ne_of_gt hB_pos, ne_of_gt hC_pos]
      rw [heq] at htot; exact htot
    have hd_L' : ∀ x ∈ Set.Ioc (0 : ℝ) b, HasDerivAt L' (L'' x) x := fun x hx => by
      have hu := hu_pos x hx.2
      have hl : HasDerivAt (fun t : ℝ => 1 + μ - μ * t) (-μ) x := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul μ).const_sub (1 + μ)
      have h1 := (((hl.rpow_const (p := q - 1) (Or.inl (ne_of_gt hu))).const_mul μ).div_const B).fun_neg
      have h2 := ((hasDerivAt_id x).rpow_const (p := p - 1) (Or.inl (ne_of_gt hx.1))).div_const C
      have htot := (h1.fun_sub h2).sub_const α₁
      have heq : -(μ * (-μ * (q - 1) * (1 + μ - μ * x) ^ (q - 1 - 1)) / B) -
          1 * (p - 1) * id x ^ (p - 1 - 1) / C = L'' x := by
        dsimp only [L'', id_eq]
        rw [show q - 1 - 1 = q - 2 by ring, show p - 1 - 1 = p - 2 by ring]
        field_simp [ne_of_gt hB_pos, ne_of_gt hC_pos]
      rw [heq] at htot; exact htot
    -- Sign factorization of `L''` via unimodal `ψ(x) = (q - 2) ln(1 + μ - μ x) + (2 - p) ln x`
    let ψ : ℝ → ℝ := fun x => (q - 2) * Real.log (1 + μ - μ * x) + (2 - p) * Real.log x
    have hc1_gt1 : 1 < B / C := by
      have hM : 1 < B ^ (1 / q) / C ^ (1 / p) := hM_gt1
      have hCpow : 0 < C ^ (1 / p) := Real.rpow_pos_of_pos hC_pos _
      have hBgt : C ^ (1 / p) < B ^ (1 / q) := (one_lt_div hCpow).mp hM
      have hpow := Real.rpow_lt_rpow (le_of_lt hCpow) hBgt (by linarith : 0 < q)
      rw [← Real.rpow_mul (le_of_lt hC_pos), ← Real.rpow_mul (le_of_lt hB_pos),
        one_div_mul_cancel (by linarith : q ≠ 0), Real.rpow_one] at hpow
      have hC_le : C ≤ C ^ (1 / p * q) := by
        have hexp : 1 ≤ 1 / p * q := by rw [one_div_mul_eq_div, one_le_div (by linarith)]; linarith
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC_ge1 hexp
      exact (one_lt_div hC_pos).mpr (lt_of_le_of_lt hC_le hpow)
    set K : ℝ := Real.log ((B / C) * (p - 1) / (μ ^ 2 * (q - 1)))
    have hK_pos : 0 < K := by
      apply Real.log_pos
      rw [one_lt_div (by positivity)]
      have h1 : p - 1 < (B / C) * (p - 1) := lt_mul_of_one_lt_left (by linarith) hc1_gt1
      linarith
    have hL''_fac : ∀ x ∈ Set.Ioc (0 : ℝ) b,
        L'' x = (μ ^ 2 * (q - 1) * x ^ (p - 2) / B) * (Real.exp (ψ x) - Real.exp K) := by
      intro x hx
      have hu := hu_pos x hx.2
      have hfrac : 0 < (B / C) * (p - 1) / (μ ^ 2 * (q - 1)) := by positivity
      rw [Real.exp_log hfrac]
      have hexp_ψ : Real.exp (ψ x) = (1 + μ - μ * x) ^ (q - 2) / x ^ (p - 2) := by
        dsimp only [ψ]
        rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hx.1, ← Real.exp_sub]
        congr 1; ring
      rw [hexp_ψ]
      dsimp only [L'']
      have hxp : x ^ (p - 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx.1 _)
      field_simp [ne_of_gt hB_pos, ne_of_gt hC_pos, ne_of_gt hμ0, show q - 1 ≠ 0 by linarith, hxp]
    -- Unimodality of `ψ` around `x₀ = (2 - p)(1 + μ) / ((q - p) μ) > 1`
    set x₀ : ℝ := (2 - p) * (1 + μ) / ((q - p) * μ)
    have hx₀_gt1 : 1 < x₀ := by
      dsimp only [x₀]
      rw [one_lt_div (mul_pos (by linarith) hμ0)]
      have h1 : (q - 1) * μ ≤ (p - 1) / μ := by
        rw [le_div_iff₀ hμ0]
        calc (q - 1) * μ * μ = (q - 1) * μ ^ 2 := by ring
          _ ≤ p - 1 := hspec
      have h2 : (q - p) * μ ≤ (p - 1) / μ * (1 - μ ^ 2) := by
        have hrew : (q - p) * μ = (q - 1) * μ - (p - 1) * μ := by ring
        have hrew2 : (p - 1) / μ * (1 - μ ^ 2) = (p - 1) / μ - (p - 1) * μ := by
          field_simp [ne_of_gt hμ0]
        linarith
      have h3 : (p - 1) / μ * (1 - μ ^ 2) < 1 - μ ^ 2 := by
        have hp1 : (p - 1) / μ < 1 := (div_lt_one hμ0).mpr (by linarith)
        have h1m : 0 < 1 - μ ^ 2 := by
          have : μ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hμ0) hμ_half 2
          linarith
        exact mul_lt_of_lt_one_left h1m hp1
      have h4 : 1 - μ ^ 2 < (2 - p) * (1 + μ) := by
        have hfac : 1 - μ ^ 2 = (1 - μ) * (1 + μ) := by ring
        rw [hfac]
        exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
      linarith
    have hd_ψ : ∀ x ∈ Set.Ioc (0 : ℝ) b,
        HasDerivAt ψ (((2 - p) * (1 + μ) - (q - p) * μ * x) / (x * (1 + μ - μ * x))) x := by
      intro x hx
      have hu := hu_pos x hx.2
      have hl : HasDerivAt (fun t : ℝ => 1 + μ - μ * t) (-μ) x := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul μ).const_sub (1 + μ)
      have h1 := (hl.log (ne_of_gt hu)).const_mul (q - 2)
      have h2 := (Real.hasDerivAt_log (ne_of_gt hx.1)).const_mul (2 - p)
      have hsum := h1.fun_add h2
      have heq : (q - 2) * (-μ / (1 + μ - μ * x)) + (2 - p) * x⁻¹ =
          ((2 - p) * (1 + μ) - (q - p) * μ * x) / (x * (1 + μ - μ * x)) := by
        field_simp [ne_of_gt hx.1, ne_of_gt hu]; ring
      rw [heq] at hsum; exact hsum
    have hψ_mono : StrictMonoOn ψ (Set.Ioc 0 (min x₀ b)) := by
      have hqpμ : 0 < (q - p) * μ := mul_pos (by linarith) hμ0
      have hx0eq : (q - p) * μ * x₀ = (2 - p) * (1 + μ) := by
        dsimp only [x₀]; field_simp [ne_of_gt hqpμ]
      refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (min x₀ b))
        (fun t ht => (hd_ψ t ⟨ht.1, le_trans ht.2 (min_le_right _ _)⟩).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ioc] at ht
          have htb : t ≤ b := le_trans (le_of_lt ht.2) (min_le_right _ _)
          rw [(hd_ψ t ⟨ht.1, htb⟩).deriv]
          have htx : t < x₀ := lt_of_lt_of_le ht.2 (min_le_left _ _)
          have hmul : (q - p) * μ * t < (q - p) * μ * x₀ := mul_lt_mul_of_pos_left htx hqpμ
          exact div_pos (by linarith) (mul_pos ht.1 (hu_pos t htb)))
    have hψ_anti : StrictAntiOn ψ (Set.Icc (min x₀ b) b) := by
      have hqpμ : 0 < (q - p) * μ := mul_pos (by linarith) hμ0
      have hx0eq : (q - p) * μ * x₀ = (2 - p) * (1 + μ) := by
        dsimp only [x₀]; field_simp [ne_of_gt hqpμ]
      have hmin_pos : 0 < min x₀ b := lt_min (by linarith) (by linarith)
      refine strictAntiOn_of_deriv_neg (convex_Icc (min x₀ b) b)
        (fun t ht => (hd_ψ t ⟨lt_of_lt_of_le hmin_pos ht.1, ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have htpos : 0 < t := lt_trans hmin_pos ht.1
          rw [(hd_ψ t ⟨htpos, le_of_lt ht.2⟩).deriv]
          have htx : x₀ < t := by
            rcases le_total x₀ b with h | h
            · rw [min_eq_left h] at ht; exact ht.1
            · rw [min_eq_right h] at ht; linarith [ht.1, ht.2]
          have hmul : (q - p) * μ * x₀ < (q - p) * μ * t := mul_lt_mul_of_pos_left htx hqpμ
          exact div_neg_of_neg_of_pos (by linarith) (mul_pos htpos (hu_pos t (le_of_lt ht.2))))
    -- Helper: between any two zeros `u < v` of `L` in `[0, b]`, there exists `d ∈ (u, v)` with `ψ d ≥ K`
    have hex_d_between : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ b → L u = 0 → L v = 0 →
        ∃ d ∈ Set.Ioo u v, K ≤ ψ d := by
      intro u v hu0 huv hvb hLu hLv
      set mid := (u + v) / 2
      have hum : u < mid := by dsimp only [mid]; linarith
      have hmv : mid < v := by dsimp only [mid]; linarith
      have hLmid : L mid ≤ 0 := hL_nonpos mid (by linarith) (by linarith)
      obtain ⟨a₁, ha₁, hsa₁⟩ := exists_hasDerivAt_eq_slope L L' hum
        (hL_cont.mono (Set.Icc_subset_Icc hu0 (by linarith)))
        (fun t ht => hd_L t ⟨lt_of_le_of_lt hu0 ht.1, by linarith [ht.2]⟩)
      obtain ⟨b₁, hb₁, hsb₁⟩ := exists_hasDerivAt_eq_slope L L' hmv
        (hL_cont.mono (Set.Icc_subset_Icc (by linarith) hvb))
        (fun t ht => hd_L t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hL'a₁ : L' a₁ ≤ 0 := by rw [hsa₁, hLu, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg hLmid (by linarith)
      have hL'b₁ : 0 ≤ L' b₁ := by rw [hsb₁, hLv, zero_sub]; exact div_nonneg (by linarith) (by linarith)
      have hab₁ : a₁ < b₁ := lt_trans ha₁.2 hb₁.1
      have ha₁_pos : 0 < a₁ := lt_of_le_of_lt hu0 ha₁.1
      obtain ⟨d, hd, hsd⟩ := exists_hasDerivAt_eq_slope L' L'' hab₁
        (fun t ht => (hd_L' t ⟨lt_of_lt_of_le ha₁_pos ht.1, le_trans ht.2 (le_trans (le_of_lt hb₁.2) hvb)⟩).continuousAt.continuousWithinAt)
        (fun t ht => hd_L' t ⟨lt_trans ha₁_pos ht.1, le_trans (le_of_lt (lt_trans ht.2 hb₁.2)) hvb⟩)
      have hL''d : 0 ≤ L'' d := by rw [hsd]; exact div_nonneg (by linarith) (by linarith)
      have hd_in : d ∈ Set.Ioo u v := ⟨lt_trans ha₁.1 hd.1, lt_trans hd.2 hb₁.2⟩
      have hd_pos : 0 < d := lt_of_le_of_lt hu0 hd_in.1
      have hd_leb : d ≤ b := le_trans (le_of_lt hd_in.2) hvb
      rw [hL''_fac d ⟨hd_pos, hd_leb⟩] at hL''d
      have hfac : 0 < μ ^ 2 * (q - 1) * d ^ (p - 2) / B := by positivity
      have hexp : Real.exp K ≤ Real.exp (ψ d) := by
        have := nonneg_of_mul_nonneg_right hL''d hfac; linarith
      exact ⟨d, hd_in, Real.exp_le_exp.mp hexp⟩
    -- At most 2 zeros of `L` in `[0, b]`
    have hL_at_most_2 : ∀ z₁ z₂ z₃ : ℝ, 0 ≤ z₁ → z₁ < z₂ → z₂ < z₃ → z₃ ≤ b →
        L z₁ = 0 → L z₂ = 0 → L z₃ = 0 → False := by
      intro z₁ z₂ z₃ hz₁0 h12 h23 hz₃b hL1 hL2 hL3
      obtain ⟨d₁, hd₁, hψd₁⟩ := hex_d_between z₁ z₂ hz₁0 h12 (le_trans (le_of_lt h23) hz₃b) hL1 hL2
      obtain ⟨d₂, hd₂, hψd₂⟩ := hex_d_between z₂ z₃ (by linarith) h23 hz₃b hL2 hL3
      -- For all `x ∈ (d₁, d₂)`, `K < ψ x`, hence `L'' x > 0`
      have hL''_pos_mid : ∀ x ∈ Set.Ioo d₁ d₂, 0 < L'' x := by
        intro x hx
        have hxpos : 0 < x := lt_trans (lt_of_le_of_lt hz₁0 hd₁.1) hx.1
        have hxb : x ≤ b := le_trans (le_of_lt (lt_trans hx.2 hd₂.2)) hz₃b
        have hK_lt_ψ : K < ψ x := by
          rcases le_or_gt x (min x₀ b) with hxm | hxm
          · have h1 := hψ_mono ⟨lt_of_le_of_lt hz₁0 hd₁.1, le_trans (le_of_lt hx.1) hxm⟩ ⟨hxpos, hxm⟩ hx.1
            linarith
          · have h2 := hψ_anti ⟨le_of_lt hxm, hxb⟩
              ⟨le_of_lt (lt_trans hxm hx.2), le_trans (le_of_lt hd₂.2) hz₃b⟩ hx.2
            linarith
        rw [hL''_fac x ⟨hxpos, hxb⟩]
        exact mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_exp.mpr hK_lt_ψ))
      -- `z₂ ∈ (d₁, d₂)` is an interior maximum of `L`, so `L' z₂ = 0`
      have hloc_z₂ : IsLocalMax L z₂ := by
        have hδ : 0 < min z₂ (b - z₂) := lt_min (by linarith) (by linarith)
        filter_upwards [Metric.ball_mem_nhds z₂ hδ] with t ht
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht0 : 0 ≤ t := by linarith [(abs_lt.mp ht).1, min_le_left z₂ (b - z₂)]
        have htb : t ≤ b := by linarith [(abs_lt.mp ht).2, min_le_right z₂ (b - z₂)]
        rw [hL2]; exact hL_nonpos t ht0 htb
      have hL'z₂ : L' z₂ = 0 := hloc_z₂.hasDerivAt_eq_zero (hd_L z₂ ⟨by linarith, by linarith⟩)
      -- `L'` is strictly increasing on `(d₁, d₂)`, so `L' > 0` on `(z₂, d₂)`, forcing `L > 0`
      have hL'_strict : StrictMonoOn L' (Set.Ioo d₁ d₂) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioo d₁ d₂)
          (fun t ht => (hd_L' t ⟨lt_trans (lt_of_le_of_lt hz₁0 hd₁.1) ht.1,
            le_trans (le_of_lt (lt_trans ht.2 hd₂.2)) hz₃b⟩).continuousAt.continuousWithinAt)
          (fun t ht => by
            rw [interior_Ioo] at ht
            rw [(hd_L' t ⟨lt_trans (lt_of_le_of_lt hz₁0 hd₁.1) ht.1,
              le_trans (le_of_lt (lt_trans ht.2 hd₂.2)) hz₃b⟩).deriv]
            exact hL''_pos_mid t ht)
      set wmid := (z₂ + d₂) / 2
      have hzw : z₂ < wmid := by dsimp only [wmid]; linarith [hd₂.1]
      have hwmid_le : wmid ≤ b := by dsimp only [wmid]; linarith [hd₂.2]
      obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope L L' hzw
        (hL_cont.mono (Set.Icc_subset_Icc (by linarith) hwmid_le))
        (fun t ht => hd_L t ⟨by linarith [ht.1], by linarith [ht.2, hwmid_le]⟩)
      have hL'c : 0 < L' c := by
        rw [← hL'z₂]
        exact hL'_strict ⟨hd₁.2, hd₂.1⟩ ⟨lt_trans hd₁.2 hc.1, lt_trans hc.2 (by dsimp only [wmid]; linarith [hd₂.1])⟩ hc.1
      rw [hsc, hL2, sub_zero] at hL'c
      have hLw_pos : 0 < L wmid := (div_pos_iff_of_pos_right (by linarith)).mp hL'c
      linarith [hL_nonpos wmid (by linarith) hwmid_le]
    -- Show every positive-weight atom `y j` is either `< 1` or `= b`, with at most one value `< 1`
    have hno_interior_upper : ∀ j₂ : Fin 3, 0 < w j₂ → xbar < y j₂ → y j₂ < b → False := by
      intro j₂ hj₂_pos hj₂_gt hj₂_lt
      set y₂ := y j₂
      -- There must be some `j₁` with `w j₁ > 0` and `y j₁ < xbar`
      have hex_j₁ : ∃ j₁ : Fin 3, 0 < w j₁ ∧ y j₁ < xbar := by
        by_contra hall
        push Not at hall
        have hdiff : ∑ j : Fin 3, w j * (y j - xbar) = 0 := by
          have : ∑ j : Fin 3, w j * (y j - xbar) = (∑ j : Fin 3, w j * y j) - xbar * ∑ j : Fin 3, w j := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
          rw [this, hmean, hw1]; dsimp only [xbar]; ring
        have hterm_nn : ∀ j : Fin 3, 0 ≤ w j * (y j - xbar) := fun j => by
          rcases (hw0 j).eq_or_lt with hj0 | hjpos
          · rw [← hj0, zero_mul]
          · exact mul_nonneg (le_of_lt hjpos) (by linarith [hall j hjpos])
        have hj₂_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).mp hdiff j₂ (Finset.mem_univ j₂)
        have : 0 < w j₂ * (y j₂ - xbar) := mul_pos hj₂_pos (by linarith)
        linarith
      obtain ⟨j₁, hj₁_pos, hj₁_lt⟩ := hex_j₁
      set y₁ := y j₁
      have hLy₁ : L y₁ = 0 := hL_support j₁ hj₁_pos
      have hLy₂ : L y₂ = 0 := hL_support j₂ hj₂_pos
      -- Every positive-weight `j` has `y j = y₁` or `y j = y₂` (since `L` has at most 2 zeros)
      have hall_two : ∀ j : Fin 3, 0 < w j → y j = y₁ ∨ y j = y₂ := by
        intro j hj
        by_contra hne
        push Not at hne
        have hLj : L (y j) = 0 := hL_support j hj
        rcases lt_or_gt_of_ne hne.1 with hlt1 | hgt1
        · exact hL_at_most_2 (y j) y₁ y₂ (hy0 j) hlt1 (lt_trans hj₁_lt hj₂_gt) (le_of_lt hj₂_lt) hLj hLy₁ hLy₂
        · rcases lt_or_gt_of_ne hne.2 with hlt2 | hgt2
          · exact hL_at_most_2 y₁ (y j) y₂ (hy0 j₁) hgt1 hlt2 (le_of_lt hj₂_lt) hLy₁ hLj hLy₂
          · exact hL_at_most_2 y₁ y₂ (y j) (hy0 j₁) (lt_trans hj₁_lt hj₂_gt) hgt2 (hyb j) hLy₁ hLy₂ hLj
      -- Prove `L' b < 0`
      obtain ⟨d₁, hd₁, hψd₁⟩ := hex_d_between y₁ y₂ (hy0 j₁) (lt_trans hj₁_lt hj₂_gt) (le_of_lt hj₂_lt) hLy₁ hLy₂
      have hloc_y₂ : IsLocalMax L y₂ := by
        have hδ : 0 < min y₂ (b - y₂) := lt_min (by linarith) (by linarith)
        filter_upwards [Metric.ball_mem_nhds y₂ hδ] with t ht
        rw [Metric.mem_ball, Real.dist_eq] at ht
        rw [hLy₂]; exact hL_nonpos t (by linarith [(abs_lt.mp ht).1, min_le_left y₂ (b - y₂)])
          (by linarith [(abs_lt.mp ht).2, min_le_right y₂ (b - y₂)])
      have hy₂_pos : 0 < y₂ := lt_trans hxbar_pos hj₂_gt
      have hL'y₂ : L' y₂ = 0 := hloc_y₂.hasDerivAt_eq_zero (hd_L y₂ ⟨hy₂_pos, le_of_lt hj₂_lt⟩)
      have hψy₂_le : ψ y₂ ≤ K := by
        by_contra hgtK
        push Not at hgtK
        have hL''y₂_pos : 0 < L'' y₂ := by
          rw [hL''_fac y₂ ⟨hy₂_pos, le_of_lt hj₂_lt⟩]
          have hfac : 0 < μ ^ 2 * (q - 1) * y₂ ^ (p - 2) / B :=
            div_pos (mul_pos (mul_pos (sq_pos_of_pos hμ0) (by linarith)) (Real.rpow_pos_of_pos hy₂_pos _)) hB_pos
          exact mul_pos hfac (sub_pos.mpr (Real.exp_lt_exp.mpr hgtK))
        have htend : Filter.Tendsto (slope L' y₂) (nhdsWithin y₂ (Set.Ioi y₂)) (nhds (L'' y₂)) := by
          have h := hasDerivWithinAt_iff_tendsto_slope.mp
            ((hd_L' y₂ ⟨by linarith, le_of_lt hj₂_lt⟩).hasDerivWithinAt (s := Set.Ici y₂))
          have hdiff : Set.Ici y₂ \ {y₂} = Set.Ioi y₂ := by ext x; simp [lt_iff_le_and_ne, ne_comm]
          rwa [hdiff] at h
        have hev : {t : ℝ | 0 < slope L' y₂ t} ∈ nhdsWithin y₂ (Set.Ioi y₂) :=
          htend (lt_mem_nhds hL''y₂_pos)
        obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
        set ε := min (δ / 2) ((b - y₂) / 2)
        have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
        have hL'_pos_on : ∀ t ∈ Set.Ioo y₂ (y₂ + ε), 0 < L' t := by
          intro t ht
          have hdist : t ∈ Metric.ball y₂ δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [ht.1])]
            exact lt_of_lt_of_le (by linarith [ht.2]) (le_trans (min_le_left _ _) (by linarith))
          have hs : 0 < slope L' y₂ t := hδ ⟨hdist, ht.1⟩
          rw [slope_def_field, hL'y₂, sub_zero] at hs
          exact (div_pos_iff_of_pos_right (by linarith [ht.1])).mp hs
        obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope L L' (by linarith : y₂ < y₂ + ε)
          (hL_cont.mono (Set.Icc_subset_Icc (by linarith) (by linarith [min_le_right (δ / 2) ((b - y₂) / 2)])))
          (fun t ht => hd_L t ⟨by linarith [ht.1], by linarith [ht.2, min_le_right (δ / 2) ((b - y₂) / 2)]⟩)
        have hL'c := hL'_pos_on c hc
        rw [hsc, hLy₂, sub_zero] at hL'c
        have hLpos : 0 < L (y₂ + ε) := (div_pos_iff_of_pos_right (by linarith)).mp hL'c
        linarith [hL_nonpos (y₂ + ε) (by linarith) (by linarith [min_le_right (δ / 2) ((b - y₂) / 2)])]
      -- Since `ψ y₂ ≤ K ≤ ψ d₁` with `d₁ < y₂`, we must have `x₀ < y₂`
      have hx₀_lt_y₂ : x₀ < y₂ := by
        by_contra hle
        push Not at hle
        have hlt := hψ_mono ⟨lt_of_le_of_lt (hy0 j₁) hd₁.1, le_trans (le_of_lt hd₁.2) (le_min hle (le_of_lt hj₂_lt))⟩
          ⟨by linarith, le_min hle (le_of_lt hj₂_lt)⟩ hd₁.2
        linarith
      -- Hence `L'' < 0` on `(y₂, b]`, so `L' b < L' y₂ = 0`
      have hL'_anti : StrictAntiOn L' (Set.Icc y₂ b) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc y₂ b)
          (fun t ht => (hd_L' t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            rw [(hd_L' t ⟨by linarith [ht.1], le_of_lt ht.2⟩).deriv]
            rw [hL''_fac t ⟨by linarith [ht.1], le_of_lt ht.2⟩]
            have hψ_lt : ψ t < ψ y₂ :=
              hψ_anti ⟨le_trans (min_le_left _ _) (le_of_lt hx₀_lt_y₂), le_of_lt hj₂_lt⟩
                ⟨le_trans (min_le_left _ _) (le_of_lt (lt_trans hx₀_lt_y₂ ht.1)), le_of_lt ht.2⟩ ht.1
            have htpos : 0 < t := lt_trans hy₂_pos ht.1
            have hfac : 0 < μ ^ 2 * (q - 1) * t ^ (p - 2) / B :=
              div_pos (mul_pos (mul_pos (sq_pos_of_pos hμ0) (by linarith)) (Real.rpow_pos_of_pos htpos _)) hB_pos
            exact mul_neg_of_pos_of_neg hfac (sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith))))
      have hL'b_neg : L' b < 0 := by
        rw [← hL'y₂]; exact hL'_anti ⟨le_rfl, le_of_lt hj₂_lt⟩ ⟨le_of_lt hj₂_lt, le_rfl⟩ hj₂_lt
      -- Perturb `(b, (y₁, y₂), (1 - s, s))` in `Km m`: `b_ε = b - ε`, `s_ε = s + ε / ((m - 1)(y₂ - y₁))`
      set s : ℝ := (xbar - y₁) / (y₂ - y₁)
      have hs0 : 0 < s := div_pos (by linarith) (by linarith)
      have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hsum_w_eq : ∀ ψf : ℝ → ℝ, ∑ j : Fin 3, w j * ψf (y j) = (1 - s) * ψf y₁ + s * ψf y₂ := by
        intro ψf
        set s₁tot := ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₁), w j
        set s₂tot := ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₂), w j
        have hdisj : Disjoint ((Finset.univ : Finset (Fin 3)).filter fun j => y j = y₁)
            ((Finset.univ : Finset (Fin 3)).filter fun j => y j = y₂) := by
          rw [Finset.disjoint_filter]
          intro j _ h1 h2; linarith [h1.symm.trans h2]
        have hsplit_any : ∀ g : ℝ → ℝ, ∑ j : Fin 3, w j * g (y j) = s₁tot * g y₁ + s₂tot * g y₂ := by
          intro g
          have h1 : ∑ j : Fin 3, w j * g (y j) =
              ∑ j ∈ ((Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₁)) ∪
                    ((Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₂)), w j * g (y j) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not => ?_
            rcases (hw0 j).eq_or_lt with hj0 | hjpos
            · rw [← hj0, zero_mul]
            · exfalso; apply hj_not
              rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
              rcases hall_two j hjpos with h | h
              · exact Or.inl ⟨Finset.mem_univ j, h⟩
              · exact Or.inr ⟨Finset.mem_univ j, h⟩
          rw [h1, Finset.sum_union hdisj]
          have ha : ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₁), w j * g (y j) =
              s₁tot * g y₁ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
          have hb' : ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₂), w j * g (y j) =
              s₂tot * g y₂ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
          rw [ha, hb']
        have hs12_sum : s₁tot + s₂tot = 1 := by
          have := hsplit_any (fun _ => 1); simp only [mul_one] at this; linarith [hw1]
        have hs12_mean : s₁tot * y₁ + s₂tot * y₂ = xbar := by
          have := hsplit_any id; simp only [id_eq] at this; linarith [hmean]
        have hs2_eq : s₂tot = s := by
          dsimp only [s]
          rw [eq_div_iff (by linarith : y₂ - y₁ ≠ 0)]
          have hs1_sub : s₁tot = 1 - s₂tot := by linarith
          rw [hs1_sub] at hs12_mean
          linarith
        have hs1_eq : s₁tot = 1 - s := by linarith
        rw [hsplit_any ψf, hs1_eq, hs2_eq]
      set δ₀ : ℝ := min (min (b - 1) (b - y₂)) ((1 - s) * ((m : ℝ) - 1) * (y₂ - y₁))
      have hδ₀_pos : 0 < δ₀ :=
        lt_min (lt_min (by linarith) (by linarith))
          (mul_pos (mul_pos (by linarith) hm1pos) (by linarith))
      let yP : Fin 3 → ℝ := ![y₁, y₂, y₂]
      let wP : ℝ → Fin 3 → ℝ := fun ε =>
        ![1 - s - ε / (((m : ℝ) - 1) * (y₂ - y₁)), s + ε / (((m : ℝ) - 1) * (y₂ - y₁)), 0]
      let zP : ℝ → Mix3 := fun ε => (b - ε, yP, wP ε)
      let GP : ℝ → ℝ := fun ε => (1 / q) * Real.log (mixB m μ q (zP ε)) -
        (1 / p) * Real.log (mixC m p (zP ε))
      have hBP_eq : ∀ ε, mixB m μ q (zP ε) =
          (1 / (m : ℝ)) * (1 + μ - μ * (b - ε)) ^ q +
          (((m : ℝ) - 1) / (m : ℝ)) * ((1 - s) * (1 + μ - μ * y₁) ^ q + s * (1 + μ - μ * y₂) ^ q) +
          (ε / ((m : ℝ) * (y₂ - y₁))) * ((1 + μ - μ * y₂) ^ q - (1 + μ - μ * y₁) ^ q) := by
        intro ε
        unfold mixB zP; rw [Fin.sum_univ_three]
        simp only [yP, wP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [ne_of_gt hmpos, ne_of_gt hm1pos, show y₂ - y₁ ≠ 0 by linarith]; ring
      have hCP_eq : ∀ ε, mixC m p (zP ε) =
          (1 / (m : ℝ)) * (b - ε) ^ p +
          (((m : ℝ) - 1) / (m : ℝ)) * ((1 - s) * y₁ ^ p + s * y₂ ^ p) +
          (ε / ((m : ℝ) * (y₂ - y₁))) * (y₂ ^ p - y₁ ^ p) := by
        intro ε
        unfold mixC zP; rw [Fin.sum_univ_three]
        simp only [yP, wP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [ne_of_gt hmpos, ne_of_gt hm1pos, show y₂ - y₁ ≠ 0 by linarith]; ring
      have hBP0 : mixB m μ q (zP 0) = B := by
        rw [hBP_eq 0]; dsimp only [B]; unfold mixB; rw [hsum_w_eq (fun x => (1 + μ - μ * x) ^ q)]; ring
      have hCP0 : mixC m p (zP 0) = C := by
        rw [hCP_eq 0]; dsimp only [C]; unfold mixC; rw [hsum_w_eq (fun x => x ^ p)]; ring
      have hd_GP : HasDerivAt GP (-(L' b / (m : ℝ))) 0 := by
        have hlin_u : HasDerivAt (fun ε : ℝ => 1 + μ - μ * (b - ε)) μ 0 := by
          have h : HasDerivAt (fun ε : ℝ => (1 + μ - μ * b) + μ * ε) μ 0 := by
            simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul μ).const_add (1 + μ - μ * b)
          exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => by ring)
        have hlin_b : HasDerivAt (fun ε : ℝ => b - ε) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub b
        have hlin_e : HasDerivAt (fun ε : ℝ => ε / ((m : ℝ) * (y₂ - y₁))) (1 / ((m : ℝ) * (y₂ - y₁))) 0 := by
          simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).div_const ((m : ℝ) * (y₂ - y₁))
        have hdB : HasDerivAt (fun ε => mixB m μ q (zP ε))
            ((1 / (m : ℝ)) * (μ * q * (1 + μ - μ * b) ^ (q - 1)) +
              (1 / ((m : ℝ) * (y₂ - y₁))) * ((1 + μ - μ * y₂) ^ q - (1 + μ - μ * y₁) ^ q)) 0 := by
          have h := (((hlin_u.rpow_const (p := q) (Or.inl (by simp [ne_of_gt (hu_pos b le_rfl)]))).const_mul (1 / (m : ℝ))).add_const
            ((((m : ℝ) - 1) / (m : ℝ)) * ((1 - s) * (1 + μ - μ * y₁) ^ q + s * (1 + μ - μ * y₂) ^ q))).fun_add
            (hlin_e.mul_const ((1 + μ - μ * y₂) ^ q - (1 + μ - μ * y₁) ^ q))
          have h' := h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => hBP_eq ε)
          simpa only [sub_zero] using h'
        have hdC : HasDerivAt (fun ε => mixC m p (zP ε))
            ((1 / (m : ℝ)) * (-1 * p * b ^ (p - 1)) +
              (1 / ((m : ℝ) * (y₂ - y₁))) * (y₂ ^ p - y₁ ^ p)) 0 := by
          have h := (((hlin_b.rpow_const (p := p) (Or.inl (by simp [show b ≠ 0 by linarith]))).const_mul (1 / (m : ℝ))).add_const
            ((((m : ℝ) - 1) / (m : ℝ)) * ((1 - s) * y₁ ^ p + s * y₂ ^ p))).fun_add
            (hlin_e.mul_const (y₂ ^ p - y₁ ^ p))
          have h' := h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => hCP_eq ε)
          simpa only [sub_zero] using h'
        have hsub := ((hdB.log (by rw [hBP0]; exact ne_of_gt hB_pos)).const_mul (1 / q)).fun_sub
          ((hdC.log (by rw [hCP0]; exact ne_of_gt hC_pos)).const_mul (1 / p))
        rw [hBP0, hCP0] at hsub
        have hφ_diff : (φ y₂ - φ y₁) / (y₂ - y₁) = α₁ := by
          have h0 : L y₂ - L y₁ = 0 := by rw [hLy₂, hLy₁, sub_self]
          dsimp only [L] at h0
          rw [div_eq_iff (show y₂ - y₁ ≠ 0 by linarith)]; linarith
        have heq : 1 / q * ((1 / (m : ℝ) * (μ * q * (1 + μ - μ * b) ^ (q - 1)) +
            1 / ((m : ℝ) * (y₂ - y₁)) * ((1 + μ - μ * y₂) ^ q - (1 + μ - μ * y₁) ^ q)) / B) -
            1 / p * ((1 / (m : ℝ) * (-1 * p * b ^ (p - 1)) +
            1 / ((m : ℝ) * (y₂ - y₁)) * (y₂ ^ p - y₁ ^ p)) / C) = -(L' b / (m : ℝ)) := by
          have hrew : (1 / q) * ((1 / ((m : ℝ) * (y₂ - y₁))) * ((1 + μ - μ * y₂) ^ q - (1 + μ - μ * y₁) ^ q) / B) -
              (1 / p) * ((1 / ((m : ℝ) * (y₂ - y₁))) * (y₂ ^ p - y₁ ^ p) / C) =
              ((φ y₂ - φ y₁) / (y₂ - y₁)) / (m : ℝ) := by
            dsimp only [φ]
            field_simp [ne_of_gt hmpos, show y₂ - y₁ ≠ 0 by linarith, show p ≠ 0 by linarith,
              show q ≠ 0 by linarith, ne_of_gt hB_pos, ne_of_gt hC_pos]; ring
          have htot_eq : 1 / q * ((1 / (m : ℝ) * (μ * q * (1 + μ - μ * b) ^ (q - 1)) +
              1 / ((m : ℝ) * (y₂ - y₁)) * ((1 + μ - μ * y₂) ^ q - (1 + μ - μ * y₁) ^ q)) / B) -
              1 / p * ((1 / (m : ℝ) * (-1 * p * b ^ (p - 1)) +
              1 / ((m : ℝ) * (y₂ - y₁)) * (y₂ ^ p - y₁ ^ p)) / C) =
              ((μ * (1 + μ - μ * b) ^ (q - 1) / B + b ^ (p - 1) / C) / (m : ℝ)) +
              ((φ y₂ - φ y₁) / (y₂ - y₁)) / (m : ℝ) := by
            rw [← hrew]
            field_simp [ne_of_gt hmpos, show y₂ - y₁ ≠ 0 by linarith, show p ≠ 0 by linarith,
              show q ≠ 0 by linarith, ne_of_gt hB_pos, ne_of_gt hC_pos]; ring
          rw [htot_eq, hφ_diff]; dsimp only [L']; ring
        rw [heq] at hsub; exact hsub
      -- `GP ε ≤ GP 0` for `ε ∈ (0, δ₀)`
      have hGP_le : ∀ ε : ℝ, 0 < ε → ε < δ₀ → GP ε ≤ GP 0 := by
        intro ε hε0 hεd
        have hε_b1 : ε < b - 1 := lt_of_lt_of_le hεd (le_trans (min_le_left _ _) (min_le_left _ _))
        have hε_by2 : ε < b - y₂ := lt_of_lt_of_le hεd (le_trans (min_le_left _ _) (min_le_right _ _))
        have hε_s : ε < (1 - s) * ((m : ℝ) - 1) * (y₂ - y₁) := lt_of_lt_of_le hεd (min_le_right _ _)
        have hden_pos : 0 < ((m : ℝ) - 1) * (y₂ - y₁) := mul_pos hm1pos (by linarith)
        have hzP_mem : zP ε ∈ Km m := by
          refine ⟨by dsimp only [zP]; linarith, by dsimp only [zP]; linarith,
            fun j => by
              dsimp only [zP]
              fin_cases j
              · simp [yP, y₁, hy0 j₁]
              · simp [yP, le_of_lt hy₂_pos]
              · simp [yP, le_of_lt hy₂_pos],
            fun j => by
              dsimp only [zP]
              fin_cases j
              · simp [yP]; linarith
              · simp [yP]; linarith
              · simp [yP]; linarith,
            fun j => by
              dsimp only [zP]
              fin_cases j
              · simp only [wP, Fin.zero_eta, Matrix.cons_val_zero]
                have : ε / (((m : ℝ) - 1) * (y₂ - y₁)) ≤ 1 - s :=
                  (div_le_iff₀ hden_pos).mpr (by linarith)
                linarith
              · simp only [wP, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
                exact add_nonneg (le_of_lt hs0) (div_nonneg (le_of_lt hε0) (le_of_lt hden_pos))
              · simp [wP],
            by
              dsimp only [zP]; rw [Fin.sum_univ_three]
              simp only [wP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring,
            by
              dsimp only [zP]; rw [Fin.sum_univ_three]
              simp only [yP, wP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              dsimp only [s, xbar]
              field_simp [ne_of_gt hm1pos, show y₂ - y₁ ≠ 0 by linarith]; ring⟩
        have hle := hzstar_max hzP_mem
        obtain ⟨hCε, hBε⟩ := one_le_mixC_and_mixB hm hμ0 hμ1 hp hq hzP_mem
        have hBε_pos : 0 < mixB m μ q (zP ε) := by linarith
        have hCε_pos : 0 < mixC m p (zP ε) := by linarith
        have hlog := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hBε_pos _) (Real.rpow_pos_of_pos hCε_pos _)) hle
        unfold mixF at hlog
        rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hBε_pos _)) (ne_of_gt (Real.rpow_pos_of_pos hCε_pos _)),
          Real.log_rpow hBε_pos, Real.log_rpow hCε_pos,
          Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hB_pos _)) (ne_of_gt (Real.rpow_pos_of_pos hC_pos _)),
          Real.log_rpow hB_pos, Real.log_rpow hC_pos] at hlog
        dsimp only [GP]; rw [hBP0, hCP0]; exact hlog
      have hd_pos : 0 < -(L' b / (m : ℝ)) := neg_pos.mpr (div_neg_of_neg_of_pos hL'b_neg hmpos)
      have htend : Filter.Tendsto (slope GP 0) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (-(L' b / (m : ℝ)))) := by
        have h := hasDerivWithinAt_iff_tendsto_slope.mp (hd_GP.hasDerivWithinAt (s := Set.Ici 0))
        have hdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
        rwa [hdiff] at h
      have hev1 : {ε : ℝ | 0 < slope GP 0 ε} ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        htend (lt_mem_nhds hd_pos)
      obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev1
      set ε := min (δ / 2) (δ₀ / 2)
      have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
      have hεd : ε < δ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hdist : ε ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hslope : 0 < slope GP 0 ε := hδ ⟨hdist, hε0⟩
      rw [slope_def_field, sub_zero] at hslope
      have := hGP_le ε hε0 hεd
      have hdiv : (GP ε - GP 0) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hε0)
      linarith
    -- Therefore all positive-weight atoms lie in `{y₁, b}` for a single `y₁ ∈ [0, xbar]`
    have hex_low : ∃ j₁ : Fin 3, 0 < w j₁ ∧ y j₁ ≤ xbar := by
      by_contra hall
      push Not at hall
      have hdiff : ∑ j : Fin 3, w j * (y j - xbar) = 0 := by
        have : ∑ j : Fin 3, w j * (y j - xbar) = (∑ j : Fin 3, w j * y j) - xbar * ∑ j : Fin 3, w j := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
        rw [this, hmean, hw1]; dsimp only [xbar]; ring
      obtain ⟨j0, hj0⟩ : ∃ j0 : Fin 3, 0 < w j0 := by
        by_contra hnone; push Not at hnone
        have : ∑ j : Fin 3, w j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hnone j) (hw0 j)
        linarith [hw1]
      have hpos_sum : 0 < ∑ j : Fin 3, w j * (y j - xbar) :=
        lt_of_lt_of_le (mul_pos hj0 (by linarith [hall j0 hj0]))
          (Finset.single_le_sum (f := fun j => w j * (y j - xbar)) (fun j _ => by
            rcases (hw0 j).eq_or_lt with h0j | hpos
            · rw [← h0j, zero_mul]
            · exact mul_nonneg (le_of_lt hpos) (by linarith [hall j hpos])) (Finset.mem_univ j0))
      linarith
    obtain ⟨j₁, hj₁_pos, hj₁_le⟩ := hex_low
    set y₁ := y j₁
    -- Every positive-weight `j` has `y j = y₁` or `y j = b`
    have hall_y1_b : ∀ j : Fin 3, 0 < w j → y j = y₁ ∨ y j = b := by
      intro j hj
      by_cases hgt : xbar < y j
      · right
        rcases eq_or_lt_of_le (hyb j) with h | h
        · exact h
        · exfalso; exact hno_interior_upper j hj hgt h
      · left
        have hle : y j ≤ xbar := not_lt.mp hgt
        -- On `[0, 1]`, `L'' < 0` strictly since `ψ(x) ≤ ψ(1) = 0 < K`! So `L` has at most 1 zero in `[0, 1]`!
        by_contra hne
        have hLy1 : L y₁ = 0 := hL_support j₁ hj₁_pos
        have hLyj : L (y j) = 0 := hL_support j hj
        have hψ_le0 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ψ t ≤ 0 := fun t ht => by
          have h1 := hψ_mono.monotoneOn ⟨ht.1, le_trans ht.2 (le_min (le_of_lt hx₀_gt1) (le_of_lt hb_gt1))⟩
            ⟨zero_lt_one, le_min (le_of_lt hx₀_gt1) (le_of_lt hb_gt1)⟩ ht.2
          have hψ1 : ψ 1 = 0 := by dsimp only [ψ]; simp
          linarith
        rcases lt_or_gt_of_ne hne with hlt | hgt'
        · obtain ⟨d, hd, hψd⟩ := hex_d_between (y j) y₁ (hy0 j) hlt (le_trans hj₁_le (le_of_lt hxbar_ltb)) hLyj hLy1
          have hd1 : d ≤ 1 := le_trans (le_of_lt hd.2) (le_trans hj₁_le (le_of_lt hxbar_lt1))
          have := hψ_le0 d ⟨lt_of_le_of_lt (hy0 j) hd.1, hd1⟩
          linarith
        · obtain ⟨d, hd, hψd⟩ := hex_d_between y₁ (y j) (hy0 j₁) hgt' (hyb j) hLy1 hLyj
          have hd1 : d ≤ 1 := le_trans (le_of_lt hd.2) (le_trans hle (le_of_lt hxbar_lt1))
          have := hψ_le0 d ⟨lt_of_le_of_lt (hy0 j₁) hd.1, hd1⟩
          linarith
    -- Collapse `ν*` to `w* δ_{y₁} + (1 - w*) δ_b` with `0 < w* ≤ (m - 1) / m`
    set s₁ : ℝ := ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₁), w j
    set s₂ : ℝ := ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = b), w j
    have hy1_lt1 : y₁ < 1 := lt_of_le_of_lt hj₁_le hxbar_lt1
    have hdisj : Disjoint ((Finset.univ : Finset (Fin 3)).filter fun j => y j = y₁)
        ((Finset.univ : Finset (Fin 3)).filter fun j => y j = b) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; linarith [h1.symm.trans h2]
    have hsplit_any : ∀ g : ℝ → ℝ, ∑ j : Fin 3, w j * g (y j) = s₁ * g y₁ + s₂ * g b := by
      intro g
      have h1 : ∑ j : Fin 3, w j * g (y j) =
          ∑ j ∈ ((Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₁)) ∪
                ((Finset.univ : Finset (Fin 3)).filter (fun j => y j = b)), w j * g (y j) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not => ?_
        rcases (hw0 j).eq_or_lt with hj0 | hjpos
        · rw [← hj0, zero_mul]
        · exfalso; apply hj_not
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases hall_y1_b j hjpos with h | h
          · exact Or.inl ⟨Finset.mem_univ j, h⟩
          · exact Or.inr ⟨Finset.mem_univ j, h⟩
      rw [h1, Finset.sum_union hdisj]
      have ha : ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₁), w j * g (y j) = s₁ * g y₁ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      have hb' : ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = b), w j * g (y j) = s₂ * g b := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      rw [ha, hb']
    have hs1_pos : 0 < s₁ :=
      lt_of_lt_of_le hj₁_pos (Finset.single_le_sum (fun j _ => hw0 j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, rfl⟩))
    have hs12_sum : s₁ + s₂ = 1 := by
      have := hsplit_any (fun _ => 1); simp only [mul_one] at this; linarith [hw1]
    have hs2_nn : 0 ≤ s₂ := Finset.sum_nonneg fun j _ => hw0 j
    have hs1_le1 : s₁ ≤ 1 := by linarith
    set wstar : ℝ := (((m : ℝ) - 1) / (m : ℝ)) * s₁
    have hwstar_pos : 0 < wstar := mul_pos (by positivity) hs1_pos
    have hwstar_le : wstar ≤ ((m : ℝ) - 1) / (m : ℝ) := by
      dsimp only [wstar]
      exact mul_le_of_le_one_right (by positivity) hs1_le1
    have h1mwstar : 1 - wstar = 1 / (m : ℝ) + (((m : ℝ) - 1) / (m : ℝ)) * s₂ := by
      dsimp only [wstar]; have : s₂ = 1 - s₁ := by linarith
      rw [this]; field_simp [ne_of_gt hmpos]; ring
    have hmean_star : wstar * y₁ + (1 - wstar) * b = 1 := by
      rw [h1mwstar]
      have hms := hsplit_any id; simp only [id_eq] at hms
      rw [hmean] at hms
      have hfac : wstar * y₁ + (1 / (m : ℝ) + ((m : ℝ) - 1) / (m : ℝ) * s₂) * b =
          1 / (m : ℝ) * b + ((m : ℝ) - 1) / (m : ℝ) * (s₁ * y₁ + s₂ * b) := by
        dsimp only [wstar]; ring
      rw [hfac, ← hms]; dsimp only [xbar]; field_simp [ne_of_gt hmpos, ne_of_gt hm1pos]; ring
    have hB_star : B = wstar * (1 + μ - μ * y₁) ^ q + (1 - wstar) * (1 + μ - μ * b) ^ q := by
      dsimp only [B]; unfold mixB; rw [hsplit_any (fun x => (1 + μ - μ * x) ^ q), h1mwstar]
      dsimp only [wstar]; ring
    have hC_star : C = wstar * y₁ ^ p + (1 - wstar) * b ^ p := by
      dsimp only [C]; unfold mixC; rw [hsplit_any (fun x => x ^ p), h1mwstar]
      dsimp only [wstar]; ring
    -- Apply Lemma 7.5 (`weight_transfer_neg`) to contradict `M* > 1`!
    have hwt := weight_transfer_neg hm hμ0 hμ1 hp hp_lt hq2 hspec h2v
      (hy0 j₁) hy1_lt1 hb_gt1 hb_ltm hwstar_pos hwstar_le hmean_star
    rw [← hB_star, ← hC_star] at hwt
    have hpow := Real.rpow_le_rpow (le_of_lt hB_pos) hwt (by positivity : 0 ≤ 1 / q)
    rw [← Real.rpow_mul (le_of_lt hC_pos)] at hpow
    have hexp : q / p * (1 / q) = 1 / p := by field_simp [show p ≠ 0 by linarith, show q ≠ 0 by linarith]
    rw [hexp] at hpow
    have hF_le1 : mixF m μ p q (b, y, w) ≤ 1 := by
      unfold mixF; change B ^ (1 / q) / C ^ (1 / p) ≤ 1
      exact (div_le_one (Real.rpow_pos_of_pos hC_pos _)).mpr hpow
    linarith
  -- Transfer `mixF zstar ≤ 1` back to all `f ≥ 0` on `Fin m`
  obtain ⟨fstar, hfstar_mem, hfstar_max⟩ := exists_max_Phi hm0 (-μ) hp hq
  obtain ⟨z, hz_mem, hz_le⟩ := embed_simplex_le_Km hm hμ0 hμ1 hp hq hfstar_mem
  have hfstar_le1 : Phi (-μ) p q fstar ≤ 1 := le_trans hz_le (le_trans (hzstar_max hz_mem) hM_le1)
  exact opnorm_le_one_of_max_le_one hm2 (by linarith) (by linarith) hp hq hfstar_max hfstar_le1

/-! ### Section 8: Negative-Correlation Upper Corner (`1 + μ ≤ p < 2`, `1 + 1 / μ < q`) via Duality -/

private lemma opnorm_le_one_upper_corner {m : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1))
    (hp : 1 < p) (hp2 : p < 2) (hq_gt : 1 + 1 / μ < q)
    (h2v_dual : ∀ g : Fin m → ℝ, (∀ i, 0 ≤ g i) → IsTwoValued g →
      normR (conjExp p) (Tlam (-μ) g) ≤ normR (conjExp q) g) :
    ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → normR q (Tlam (-μ) f) ≤ normR p f := by
  have hm2 : 2 ≤ m := by omega
  have hq : 1 < q := by
    have : 0 < 1 / μ := by positivity
    linarith
  have hq'_gt1 : 1 < conjExp q := conjExp_gt_one hq
  have hq'_lt : conjExp q < 1 + μ := by
    unfold conjExp
    have hq1 : 0 < q - 1 := by linarith
    have hrew : q / (q - 1) = 1 + 1 / (q - 1) := by field_simp [ne_of_gt hq1]; ring
    rw [hrew]
    have hinv : 1 / (q - 1) < μ := by
      rw [div_lt_iff₀ hq1]
      have : 1 / μ < q - 1 := by linarith
      have := (div_lt_iff₀ hμ0).mp this
      linarith
    linarith
  have hp'_gt2 : 2 < conjExp p := by
    unfold conjExp
    rw [lt_div_iff₀ (by linarith : 0 < p - 1)]
    linarith
  have hpq : p ≤ q := by
    have : 2 ≤ 1 / μ := by
      have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
      have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hμ_half : μ ≤ 1 / 2 := le_trans hμ1 (by rw [div_le_div_iff₀ hm1 (by norm_num)]; linarith)
      rw [le_div_iff₀ hμ0]; linarith
    linarith
  have hdual := opnorm_le_one_lower_corner hm hμ0 hμ1 hq'_gt1 hq'_lt hp'_gt2 h2v_dual
  exact primal_of_dual hm2 (by linarith) (by linarith) hp hpq hdual

/-! ### Section 9: Main Theorem (`InfoTheory.Problems.HypercontractivityRibbonDiscrete.Statement`) -/

/-- Complete formal resolution of the Two-Valued Extremizer Conjecture for the `m`-ary
    symmetric channel hypercontractivity ribbon (`m ≥ 3`, `α ∈ [0, 1]`, `1 < p ≤ q`). -/
theorem proof : InfoTheory.Problems.HypercontractivityRibbonDiscrete.Statement := by
  unfold Statement
  intro m hm α h0 h1 p q hp hpq
  dsimp only
  intro htest
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := Nat.le_trans (by decide : 2 ≤ 3) hm
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set lam : ℝ := 1 - (m : ℝ) / ((m : ℝ) - 1) * α
  have hlam_lo : -(1 / ((m : ℝ) - 1)) ≤ lam := by
    dsimp only [lam]
    have hle : (m : ℝ) / ((m : ℝ) - 1) * α ≤ (m : ℝ) / ((m : ℝ) - 1) * 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hident : 1 - (m : ℝ) / ((m : ℝ) - 1) * 1 = -(1 / ((m : ℝ) - 1)) := by
      field_simp [ne_of_gt hm1pos]; ring
    linarith
  have hlam_hi : lam ≤ 1 := by
    dsimp only [lam]
    have : 0 ≤ (m : ℝ) / ((m : ℝ) - 1) * α := by positivity
    linarith
  have h2v : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → IsTwoValued f → normR q (Tlam lam f) ≤ normR p f :=
    twoValued_primal_of_test hm2 α h0 h1 hp hpq htest
  have h2v_dual : ∀ g : Fin m → ℝ, (∀ i, 0 ≤ g i) → IsTwoValued g →
      normR (conjExp p) (Tlam lam g) ≤ normR (conjExp q) g :=
    twoValued_dual_of_test hm2 α h0 h1 hp hpq htest
  -- Establish the full operator norm bound `‖T_λ f‖_q ≤ ‖f‖_p` for all `f ≥ 0`
  have hop : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → normR q (Tlam lam f) ≤ normR p f := by
    rcases eq_or_lt_of_le hpq with rfl | hpq_lt
    · exact opnorm_p_eq_q hm2 α h0 h1 hp
    · rcases eq_or_lt_of_le hlam_hi with hlam1 | hlam_lt1
      · exfalso
        rw [hlam1] at h2v
        exact false_of_lam_one_lt hm hp hpq_lt h2v
      · rcases lt_trichotomy lam 0 with hlam_neg | hlam_zero | hlam_pos
        · -- Negative correlation `lam = -μ < 0`
          set μ : ℝ := -lam
          have hμ0 : 0 < μ := by dsimp only [μ]; linarith
          have hμ1 : μ ≤ 1 / ((m : ℝ) - 1) := by dsimp only [μ]; linarith
          have hlam_eq : lam = -μ := by dsimp only [μ]; ring
          rw [hlam_eq] at h2v h2v_dual ⊢
          by_cases hp2 : 2 ≤ p
          · exact opnorm_le_one_neg_ge_two hm (by linarith) (by linarith) hp2 hpq_lt h2v
          · push Not at hp2
            by_cases hq2 : q ≤ 2
            · exact opnorm_le_one_neg_le_two hm (by linarith) (by linarith) hp hpq_lt hq2 h2v_dual
            · push Not at hq2
              -- Negative-correlation quadrant `1 < p < 2 < q`
              by_cases hp_lt : p < 1 + μ
              · exact opnorm_le_one_lower_corner hm hμ0 hμ1 hp hp_lt hq2 h2v
              · push Not at hp_lt
                by_cases hq_le : q ≤ 1 + 1 / μ
                · exact opnorm_selfdual_rect hm hμ0 hμ1 hp_lt hq_le (by linarith)
                · push Not at hq_le
                  exact opnorm_le_one_upper_corner hm hμ0 hμ1 hp hp2 hq_le h2v_dual
        · -- `lam = 0`
          rw [hlam_zero]
          exact opnorm_lam_zero hm0 hp hpq
        · -- Positive correlation `0 < lam < 1`
          exact opnorm_le_one_pos_corr hm hlam_pos hlam_lt1 hp hpq_lt h2v
  exact ribbon_of_opnorm_le_one hm2 α h0 h1 hp hpq hop

end

end InfoTheory.Solutions.HypercontractivityRibbonDiscrete

-- Check the accompanying fixed-coordinate and scalar criteria when the catalogue verifies this module.
run_cmd do
  for result in [
      ``InfoTheory.Solutions.HypercontractivityRibbonDiscrete.ribbon_iff_oneCoordinate,
      ``InfoTheory.Solutions.HypercontractivityRibbonDiscrete.ribbon_iff_scalar] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
