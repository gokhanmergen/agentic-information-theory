import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Rat.Cast.CharZero

open scoped BigOperators
open Finset

namespace InfoTheory.Solutions.MinimaxKlLargeAlphabet

/-- Positive odd-power terms of the logarithm expansion, for generic arithmetic. -/
def oddLogSum {R : Type*} [Field R] (z : R) (n : ℕ) : R :=
  ∑ k ∈ range n, 2 * (1 / (2 * (k : R) + 1)) * z ^ (2 * k + 1)

/-- Geometric bound for the remaining odd-power terms. -/
def oddLogError {R : Type*} [Field R] (z : R) (n : ℕ) : R :=
  (2 * (1 / (2 * (n : R) + 1)) * z ^ (2 * n + 1)) * (1 - z^2)⁻¹

/-- Logarithm enclosure by the odd-power series, valid for every y ≥ 1. -/
theorem logBounds_fromSeries {y : ℝ} (hy : 1 ≤ y) (n : ℕ) :
    let z := (y - 1) / (y + 1)
    oddLogSum z n ≤ Real.log y ∧ Real.log y ≤ oddLogSum z n + oddLogError z n := by
  let z := (y-1)/(y+1)
  have hz : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hz2 : z^2 < 1 := by nlinarith [mul_nonneg hz (show 0 ≤ 1-z by linarith)]
  let f := fun k : ℕ => (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * z ^ (2*k+1)
  have hlog : HasSum f (Real.log y) := by
    convert Real.hasSum_log_one_add (show 0 ≤ y - 1 by linarith) using 1 <;>
      try dsimp only [f, z]
    all_goals first | (funext k; ring) | ring
  have hfn (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
  have htail : Summable (fun i : ℕ => f (i + n)) := by
    exact (summable_nat_add_iff n).2 hlog.summable
  let c := (2 : ℝ) * (1 / (2 * (n : ℝ) + 1)) * z ^ (2*n+1)
  have hgeo := (hasSum_geometric_of_lt_one (sq_nonneg z) hz2).mul_left c
  have hterm (i : ℕ) : f (i+n) ≤ c * (z^2)^i := by
    have hden : (2 : ℝ) * n + 1 ≤ 2 * ((i+n : ℕ) : ℝ) + 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
    dsimp only [f,c]
    rw [mul_assoc (2 * (1 / (2 * (n : ℝ) + 1))), ← pow_mul, ← pow_add]
    rw [show (2*n+1) + 2*i = 2*(i+n)+1 by omega]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hden) (by norm_num))
      (pow_nonneg hz _)
  have htailBound := htail.tsum_le_tsum hterm hgeo.summable
  rw [hgeo.tsum_eq] at htailBound
  have hsplit : (∑ k ∈ range n, f k) + (∑' i, f (i+n)) = Real.log y := by
    rw [← hlog.tsum_eq]
    exact hlog.summable.sum_add_tsum_nat_add n
  have hn : 0 ≤ ∑' i, f (i+n) := tsum_nonneg fun i => hfn (i+n)
  change (∑ k ∈ range n, f k) ≤ _ ∧ _ ≤
    (∑ k ∈ range n, f k) + c * (1-z^2)⁻¹
  constructor <;> linarith

/-- Exponential Taylor upper bound for arguments in [0, 1]. -/
def unitExpUpper {R : Type*} [Field R] (x : R) (n : ℕ) : R :=
  (∑ k ∈ range n, x^k / (k.factorial : R)) +
    x^n * ((n : R) + 1) / ((n.factorial : R) * n)

theorem exp_le_unitExpUpper {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    {n : ℕ} (hn : 0 < n) : Real.exp x ≤ unitExpUpper x n :=
  Real.exp_bound' hx hx' hn

/-- The derivative at a nonnegative left endpoint bounds the secant of a power. -/
theorem pow_tangent_lower {l x : ℝ} (hl : 0 ≤ l) (hx : l ≤ x) (k : ℕ) :
    l ^ k + (k : ℝ) * l ^ (k-1) * (x-l) ≤ x ^ k := by
  rcases hx.lt_or_eq with h | rfl
  · have hh := (convexOn_pow (𝕜 := ℝ) k).le_slope_of_hasDerivAt hl (hl.trans hx) h
      (hasDerivAt_pow k l)
    rw [slope_def_field] at hh
    have hd := (le_div_iff₀ (sub_pos.mpr h)).mp hh
    linarith
  · simp

/-- A three-coefficient certificate for a product of two chords above an affine function. -/
theorem chordProduct_ge_affine {t a b c d y z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₀ : y ≤ a*c) (h₁ : y+z ≤ a*d+b*c) (h₂ : z ≤ b*d) :
    (1-t)*y + t*z ≤ ((1-t)*a+t*b) * ((1-t)*c+t*d) := by
  nlinarith [mul_nonneg (sq_nonneg (1-t)) (sub_nonneg.mpr h₀),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') ht) (sub_nonneg.mpr h₁),
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h₂)]


private def directLogBounds (x : ℚ) : ℚ × ℚ :=
  let z := (x-1)/(x+1)
  let lo := oddLogSum z 16
  (lo, lo + oddLogError z 16)

private theorem directLogBounds_correct (x : ℚ) (hx : 1 ≤ x) :
    ((directLogBounds x).1 : ℝ) ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) ≤ ((directLogBounds x).2 : ℝ) := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  simpa [directLogBounds, oddLogSum, oddLogError, Rat.cast_inv, Rat.cast_div] using
    logBounds_fromSeries hx' 16

private def logBoundsGeOne : ℕ → ℚ → ℚ × ℚ
  | 0, x => directLogBounds x
  | n+1, x =>
    if 2 < x then
      let b := logBoundsGeOne n (x/2)
      let c := directLogBounds 2
      (c.1 + b.1, c.2 + b.2)
    else directLogBounds x

private theorem logBoundsGeOne_correct (n : ℕ) (x : ℚ) (hx : 1 ≤ x) :
    ((logBoundsGeOne n x).1 : ℝ) ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) ≤ ((logBoundsGeOne n x).2 : ℝ) := by
  induction n generalizing x with
  | zero => exact directLogBounds_correct x hx
  | succ n ih =>
    unfold logBoundsGeOne
    split_ifs with h
    · have hx' : (1 : ℚ) ≤ x/2 := by linarith
      obtain ⟨hl, hu⟩ := ih (x/2) hx'
      obtain ⟨h2l, h2u⟩ := directLogBounds_correct 2 (by norm_num)
      have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
      have hxp : (0 : ℝ) < x := zero_lt_one.trans_le hxR
      have hlog : Real.log (x : ℝ) = Real.log 2 + Real.log ((x/2 : ℚ) : ℝ) := by
        rw [Rat.cast_div, Rat.cast_ofNat, ← Real.log_mul (by norm_num) (by positivity)]
        congr 1
        ring
      rw [hlog, Rat.cast_add, Rat.cast_add]
      exact ⟨add_le_add h2l hl, add_le_add h2u hu⟩
    · exact directLogBounds_correct x hx

/-- Exact rational bounds for the logarithm of a positive rational. -/
def rationalLogBounds (x : ℚ) : ℚ × ℚ :=
  if 1 ≤ x then logBoundsGeOne 8 x
  else
    let b := logBoundsGeOne 8 x⁻¹
    (-b.2, -b.1)

theorem rationalLogBounds_correct (x : ℚ) (hx : 0 < x) :
    ((rationalLogBounds x).1 : ℝ) ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) ≤ ((rationalLogBounds x).2 : ℝ) := by
  unfold rationalLogBounds
  split_ifs with h
  · exact logBoundsGeOne_correct 8 x h
  · obtain ⟨hl, hu⟩ := logBoundsGeOne_correct 8 x⁻¹ ((one_le_inv₀ hx).2 (le_of_not_ge h))
    rw [Rat.cast_inv, Real.log_inv] at hl hu
    simp only [Rat.cast_neg]
    exact ⟨by simpa only [neg_neg] using neg_le_neg hu,
      by simpa only [neg_neg] using neg_le_neg hl⟩

/-- Exact rational upper enclosure of exp(x) on [0,16]. -/
def rationalExpUpper (x : ℚ) : ℚ :=
  unitExpUpper (x/16) 16 ^ 16

theorem rationalExpUpper_correct (x : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 16) :
    Real.exp (x : ℝ) ≤ rationalExpUpper x := by
  have hxr : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hx'r : (x : ℝ) ≤ 16 := by exact_mod_cast hx'
  have h : Real.exp ((x : ℝ)/16) ≤ unitExpUpper ((x : ℝ)/16) 16 :=
    exp_le_unitExpUpper (by linarith) (by linarith) (by norm_num)
  have hp := pow_le_pow_left₀ (Real.exp_nonneg _) h 16
  rw [← Real.exp_nat_mul] at hp
  have hs : (16 : ℝ) * ((x : ℝ)/16) = x := by ring
  norm_num at hp
  rw [hs] at hp
  simpa [rationalExpUpper, unitExpUpper, Rat.cast_div] using hp

end InfoTheory.Solutions.MinimaxKlLargeAlphabet
