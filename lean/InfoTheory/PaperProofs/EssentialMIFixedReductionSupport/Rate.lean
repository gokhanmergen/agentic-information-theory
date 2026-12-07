import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

/-! The rate obtained from the dense and sparse bin estimate. -/

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

private theorem dense_factor_le {c k B q : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hq : 0 < q) (hqB : q ≤ B) (hBk : 2 * k ≤ B) :
    max (c * (1 + 1 / B) / (1 - k / B)) c ≤ c + 2 * c * (k + 1) / q := by
  have hB : 0 < B := hq.trans_le hqB
  have hden : 0 < B - k := by linarith
  have hden' : 0 < 1 - k / B := by
    rw [sub_pos, div_lt_one hB]
    linarith
  apply max_le
  · have heq : c * (1 + 1 / B) / (1 - k / B) = c + c * (k + 1) / (B - k) := by
      field_simp
      ring
    rw [heq]
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ c * (k + 1) by positivity)
      (show 0 < q / 2 by positivity) (show q / 2 ≤ B - k by linarith)
    calc
      _ ≤ c + c * (k + 1) / (q / 2) := add_le_add_right hdiv _
      _ = _ := by ring
  · have : 0 ≤ 2 * c * (k + 1) / q := by positivity
    linarith

/-- A near-uniform dense coefficient and a quadratic number of discarded sparse
indices yield the fixed-reduction error of order `N^(-1/3)`. The bound `loss ≤ 1`
supplies the finitely many smaller alphabet sizes. -/
theorem fixed_reduction_rate_of_bin_bound {N₀ B₀ : ℕ} {c k D : ℝ}
    (hN₀ : 1 ≤ N₀) (hc : 0 ≤ c) (hk : 0 ≤ k) (hD : 0 ≤ D)
    (discard : ℕ → ℕ)
    (hdis : ∀ B ≥ B₀, (discard B : ℝ) ≤ D * (B : ℝ) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N ≥ N₀, ∀ loss : ℝ, loss ∈ Set.Icc 0 1 →
      (∀ B ≥ B₀, discard B < N →
        ((N : ℝ) - (discard B : ℝ)) * loss ≤
          max (c * (1 + 1 / (B : ℝ)) / (1 - k / (B : ℝ))) c) →
      loss ≤ (c + C * (N : ℝ) ^ (-(1 / 3 : ℝ))) / (N : ℝ) := by
  let T : ℝ := max 1 (max B₀ (max (2 * k) (8 * D)))
  let K : ℝ := 2 * c * (k + 1)
  let C : ℝ := max (T ^ 4) (K + 8 * D * (c + K))
  have hT : 1 ≤ T := le_max_left _ _
  have hT₀ : 0 ≤ T := by linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 ≤ C := (pow_nonneg hT₀ 4).trans (le_max_left _ _)
  refine ⟨C, hC, fun N hN loss hz hfin => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN₀.trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  let q := (N : ℝ) ^ (1 / 3 : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos hN0 _
  have hq1 : 1 ≤ q := Real.one_le_rpow hN1 (by norm_num)
  have hqN : q ^ 3 = (N : ℝ) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  rw [le_div_iff₀ hN0]
  rw [Real.rpow_neg hN0.le]
  change loss * (N : ℝ) ≤ c + C * q⁻¹
  rw [mul_comm (loss), ← div_eq_mul_inv]
  by_cases hsmall : q < T
  · have hqT : q ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ hq.le hsmall.le 4
    have hNC : (N : ℝ) ≤ C / q := by
      apply (le_div_iff₀ hq).2
      calc
        (N : ℝ) * q = q ^ 4 := by rw [← hqN]; ring
        _ ≤ T ^ 4 := hqT
        _ ≤ C := le_max_left _ _
    have htrivial := mul_le_mul_of_nonneg_left hz.2 hN0.le
    linarith
  · have hlarge : T ≤ q := le_of_not_gt hsmall
    have hT_B : (B₀ : ℝ) ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
    have hT_k : 2 * k ≤ T :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hT_D : 8 * D ≤ T :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    let B := ⌈q⌉₊
    have hqB : q ≤ (B : ℝ) := Nat.le_ceil q
    have hB : B₀ ≤ B := by exact_mod_cast hT_B.trans (hlarge.trans hqB)
    have hB2 : (B : ℝ) ≤ 2 * q := by
      have h := Nat.ceil_lt_add_one hq.le
      change (B : ℝ) < q + 1 at h
      linarith
    let m : ℝ := discard B
    have hm : m ≤ 4 * D * q ^ 2 := by
      calc
        _ ≤ D * (B : ℝ) ^ 2 := hdis B hB
        _ ≤ D * (2 * q) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hB2 _) hD
        _ = _ := by ring
    have hmN : 2 * m ≤ (N : ℝ) := by
      have hDq := mul_le_mul_of_nonneg_right (hT_D.trans hlarge) (sq_nonneg q)
      nlinarith only [hm, hDq, hqN]
    have hlt' : m < N := by linarith
    have hlt : discard B < N := by
      change (discard B : ℝ) < (N : ℝ) at hlt'
      exact_mod_cast hlt'
    have hcoef := dense_factor_le hc hk hq hqB (hT_k.trans (hlarge.trans hqB))
    have hbound : ((N : ℝ) - m) * loss ≤ c + K / q := (hfin B hB hlt).trans hcoef
    have hKq : K / q ≤ K := (div_le_iff₀ hq).2 (by nlinarith [mul_nonneg hK (sub_nonneg.mpr hq1)])
    have hcrude : (N : ℝ) * loss ≤ 2 * (c + K) := by
      have hh := mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ 2 * ((N : ℝ) - m) by linarith) hz.1
      nlinarith only [hh, hbound, hKq]
    have hratio : m / (N : ℝ) ≤ 4 * D / q := by
      apply (div_le_iff₀ hN0).2
      calc
        _ ≤ 4 * D * q ^ 2 := hm
        _ = (4 * D / q) * (N : ℝ) := by rw [← hqN]; field_simp
    have hterm : m * loss ≤ 8 * D * (c + K) / q := by
      calc
        _ = (m / (N : ℝ)) * ((N : ℝ) * loss) := by field_simp
        _ ≤ (4 * D / q) * (2 * (c + K)) :=
          mul_le_mul hratio hcrude (mul_nonneg hN0.le hz.1) (by positivity)
        _ = _ := by ring
    have hC' : K + 8 * D * (c + K) ≤ C := le_max_right _ _
    have hCq := div_le_div_of_nonneg_right hC' hq.le
    calc
      _ = ((N : ℝ) - m) * loss + m * loss := by ring
      _ ≤ c + (K + 8 * D * (c + K)) / q := by
        rw [add_div]
        linarith only [hbound, hterm]
      _ ≤ c + C / q := add_le_add_right hCq _

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms ``fixed_reduction_rate_of_bin_bound
  for ax in axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax} in fixed_reduction_rate_of_bin_bound"

end InfoTheory.PaperProofs.EssentialMIFixedReduction
