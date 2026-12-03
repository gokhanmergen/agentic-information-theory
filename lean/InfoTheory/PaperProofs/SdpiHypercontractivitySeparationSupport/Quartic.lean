import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace InfoTheory.PaperProofs.SdpiHypercontractivitySeparation

noncomputable section

/-- The spectral algebra in the kurtosis argument, equation (spectral-id). -/
theorem spectral_identity (ρ lam : ℝ) (h : ρ ^ 2 - lam ^ 2 ≠ 0) :
    ρ ^ 2 * (1 - lam) ^ 2 / (ρ ^ 2 - lam ^ 2) =
      (1 - ρ ^ 2) + (lam - ρ ^ 2) ^ 2 / (ρ ^ 2 - lam ^ 2) := by
  field_simp [h]
  ring

/-- The exact coordinatewise optimization used in both quartic coefficients. -/
theorem quadratic_sum_max {J : Type*} [Fintype J] (D L : J → ℝ) (hD : ∀ i, 0 < D i) :
    IsGreatest
      (Set.range (fun w : J → ℝ => ∑ i, (-(D i) / 2 * (w i)^2 + L i * w i)))
      (∑ i, (L i)^2 / (2 * D i)) := by
  constructor
  · refine ⟨fun i => L i / D i, Finset.sum_congr rfl fun i _ => ?_⟩
    field_simp [(hD i).ne']
    ring
  · rintro _ ⟨w, rfl⟩
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : 0 ≤ (D i * w i - L i)^2 := sq_nonneg _
    apply (le_div_iff₀ (mul_pos two_pos (hD i))).mpr
    nlinarith only [hsq]

/-- The paper's maximized fourth-order KL coefficient in secondary eigencoordinates. -/
def klQuartic {J : Type*} [Fintype J] (ρ κ : ℝ) (lam c : J → ℝ) : ℝ :=
  ρ^2 / 24 *
    (3 * (∑ j, ρ^2 * (1 - lam j)^2 / (ρ^2 - (lam j)^2) * (c j)^2)
      - 2 * (1 - ρ^2) * κ)

/-- The kurtosis conclusion of Theorem 3(2) from the sign of its exact coefficient. -/
theorem kurtosis_of_kl_quartic_nonpos {J : Type*} [Fintype J]
    {ρ κ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (lam c : J → ℝ)
    (hlam : ∀ j, |lam j| < ρ) (hc : (∑ j, (c j)^2) = κ - 1)
    (hC : klQuartic ρ κ lam c ≤ 0) : κ ≤ 3 := by
  have hρsq : 0 < ρ^2 := sq_pos_of_pos hρ
  have hgap : 0 < 1 - ρ^2 := by nlinarith
  have ht (j : J) : 0 < ρ^2 - (lam j)^2 := by
    rcases abs_lt.mp (hlam j) with ⟨hl, hu⟩
    nlinarith [mul_pos (show 0 < ρ + lam j by linarith) (show 0 < ρ - lam j by linarith)]
  have hweighted :
      (1 - ρ^2) * (κ - 1) ≤ ∑ j, ρ^2 * (1 - lam j)^2 / (ρ^2 - (lam j)^2) * (c j)^2 := by
    rw [← hc, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [spectral_identity _ _ (ht j).ne']
    have hp : 0 ≤ (lam j - ρ^2)^2 / (ρ^2 - (lam j)^2) := div_nonneg (sq_nonneg _) (ht j).le
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  unfold klQuartic at hC
  have hbracket := nonpos_of_mul_nonpos_right hC (by positivity : 0 < ρ^2 / 24)
  by_contra! hbad
  have hp := mul_pos hgap (sub_pos.mpr hbad)
  nlinarith only [hweighted, hbracket, hp]

/-- The exact self-dual rewriting of the quadratic polynomial in Theorem 3(3). -/
theorem quadratic_self_dual (ρ C B : ℝ) {s : ℝ} (hs : 0 < s) :
    (ρ^2 * C * s^2 + B * s + C) / s =
      (B + 2 * ρ * C) + C * (ρ * Real.sqrt s - 1 / Real.sqrt s)^2 := by
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsq := Real.sq_sqrt hs.le
  generalize Real.sqrt s = u at *
  rw [← hsq]
  field_simp [hsqrt.ne']
  ring

/-- The positive interval with reciprocal endpoints for the quartic polynomial,
as in the algebraic part of Theorem 3(4). -/
theorem quadratic_positive_interval {ρ C B : ℝ} (hρ : 0 < ρ) (hC : C < 0)
    (hB : 2 * ρ * |C| < B) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < 1 / ρ ∧ 1 / ρ < hi ∧
      lo * hi = 1 / ρ^2 ∧
      ∀ s : ℝ, ρ^2 * C * s^2 + B * s + C =
        ρ^2 * C * (s - lo) * (s - hi) := by
  have hA : 0 < ρ^2 * (-C) := mul_pos (sq_pos_of_pos hρ) (neg_pos.mpr hC)
  let k := B / (ρ * (-C))
  have hk : 2 < k := by
    dsimp [k]
    rw [lt_div_iff₀ (mul_pos hρ (neg_pos.mpr hC))]
    rw [abs_of_neg hC] at hB
    nlinarith only [hB]
  let d := Real.sqrt (k^2 - 4)
  have hdisc : 0 < k^2 - 4 := by nlinarith
  have hd : 0 < d := Real.sqrt_pos.mpr hdisc
  have hd2 : d^2 = k^2 - 4 := Real.sq_sqrt hdisc.le
  have hdk : d < k := by nlinarith
  have hspan : k - 2 < d := by
    by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ k - 2 + d by linarith)]
  let lo := (k - d) / (2 * ρ)
  let hi := (k + d) / (2 * ρ)
  have hhρ : 0 < 2 * ρ := mul_pos two_pos hρ
  have hlo : 0 < lo := div_pos (sub_pos.mpr hdk) hhρ
  have hs1 : (1 : ℝ) / ρ = 2 / (2 * ρ) := by field_simp
  have hl1 : lo < 1 / ρ := by
    rw [hs1]
    exact div_lt_div_of_pos_right (by linarith [hspan]) hhρ
  have hh1 : 1 / ρ < hi := by
    rw [hs1]
    exact div_lt_div_of_pos_right (by linarith [hd]) hhρ
  have hprod : lo * hi = 1 / ρ^2 := by
    dsimp [lo, hi]
    field_simp
    nlinarith only [hd2]
  refine ⟨lo, hi, hlo, hl1, hh1, hprod, fun s => ?_⟩
  have hsum : lo + hi = k / ρ := by
    dsimp [lo, hi]
    field_simp
    ring
  have hb : ρ * (-C) * k = B := by
    dsimp [k]
    rw [mul_div_cancel₀ _ (mul_pos hρ (neg_pos.mpr hC)).ne']
  calc
    ρ^2 * C * s^2 + B * s + C =
        ρ^2 * C * (s^2 - (lo + hi) * s + lo * hi) := by
          rw [hsum, hprod, ← hb]
          field_simp
          ring
    _ = ρ^2 * C * (s - lo) * (s - hi) := by ring

end

end InfoTheory.PaperProofs.SdpiHypercontractivitySeparation
