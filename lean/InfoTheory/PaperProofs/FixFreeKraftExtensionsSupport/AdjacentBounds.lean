import Mathlib.Data.Nat.Log
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! The explicit window sizes and the loss-budget arithmetic for adjacent layers. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

/-- The window length in the adjacent-length extension bound. -/
def adjacentWindow (m : ℕ) : ℕ := 2 ^ 14 * m ^ 4 * (1 + Nat.clog 2 m)

/-- The cyclic substring length used inside the window. -/
def adjacentSubstring (m : ℕ) : ℕ := 2 * Nat.clog 2 (adjacentWindow m)

private theorem one_add_le_two_pow (n : ℕ) : 1 + n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

set_option maxHeartbeats 1500000 in
/-- The substring fits with a one-letter shift, and the error in the shifted-window
bound is at most `1/(256 m^4)`. -/
theorem adjacent_window_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ adjacentSubstring m ∧ adjacentSubstring m + 1 ≤ adjacentWindow m ∧
    (adjacentWindow m : ℝ) / 2 ^ adjacentSubstring m +
        (adjacentSubstring m : ℝ) / adjacentWindow m ≤ 1 / (256 * (m : ℝ) ^ 4) := by
  let b := Nat.clog 2 m
  let h := adjacentWindow m
  let w := adjacentSubstring m
  have hh : h = 2 ^ 14 * m ^ 4 * (1 + b) := rfl
  have hw : w = 2 * Nat.clog 2 h := rfl
  have hm4 : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hh_lower : 2 ^ 14 * (1 + b) ≤ h := by
    rw [hh]
    calc
      _ = 2 ^ 14 * 1 * (1 + b) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm4)
  have hb : m ≤ 2 ^ b := Nat.le_pow_clog (by decide) m
  have hh_upper : h ≤ 2 ^ (14 + 5 * b) := by
    rw [hh]
    calc
      _ ≤ 2 ^ 14 * (2 ^ b) ^ 4 * 2 ^ b :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
          (one_add_le_two_pow b)
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have hw₁ : 1 ≤ w := by
    have hlarge : 1 < h := by
      have : 2 ≤ 2 ^ 14 * (1 + b) := by
        rw [show 2 ^ 14 = 16384 by decide]
        omega
      omega
    have hn : 0 < Nat.clog 2 h :=
      (Nat.lt_clog_iff_pow_lt (by decide)).2 (by simpa only [pow_zero] using hlarge)
    omega
  have hw_upper : w + 1 ≤ 64 * (1 + b) := by
    have hc := Nat.clog_le_of_le_pow hh_upper
    omega
  have hw_fit : w + 1 ≤ h := by
    refine hw_upper.trans ((Nat.mul_le_mul_right _ ?_).trans hh_lower)
    decide
  have hpow : h ^ 2 ≤ 2 ^ w := by
    rw [hw, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  change 1 ≤ w ∧ w + 1 ≤ h ∧ (h : ℝ) / 2 ^ w + (w : ℝ) / h ≤ _
  refine ⟨hw₁, hw_fit, ?_⟩
  have hh_pos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hh_square : (h : ℝ) ^ 2 ≤ 2 ^ w := by exact_mod_cast hpow
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hb_pos : 0 < 1 + (b : ℝ) := by positivity
  have hh_real : (h : ℝ) = 16384 * (m : ℝ) ^ 4 * (1 + (b : ℝ)) := by
    rw [hh, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    norm_num
  have hw_real : (w : ℝ) + 1 ≤ 64 * (1 + (b : ℝ)) := by
    exact_mod_cast hw_upper
  have h₁ : (h : ℝ) / 2 ^ w ≤ 1 / h := by
    apply (div_le_div_iff₀ (by positivity) hh_pos).2
    nlinarith only [hh_square]
  calc
    _ ≤ 1 / (h : ℝ) + (w : ℝ) / h := add_le_add_left h₁ _
    _ = ((w : ℝ) + 1) / h := by ring
    _ ≤ 1 / (256 * (m : ℝ) ^ 4) := by
      rw [div_le_div_iff₀ hh_pos (by positivity), hh_real]
      have hmul := mul_le_mul_of_nonneg_right hw_real
        (show 0 ≤ 256 * (m : ℝ) ^ 4 by positivity)
      linear_combination hmul

/-- The large-request loss estimate fits the three-quarters budget. The small-request
case uses the direct shadow bound. Here `Δ` is the product of the two transition
deficits and `g` is the density of favorable endpoint pairs. -/
theorem adjacent_loss_budget {p a Δ g η M : ℝ}
    (hM : 1 ≤ M) (hp₀ : 0 ≤ p) (hp : p ≤ 3 / 4)
    (ha₀ : 0 ≤ a) (hlarge : g < a) (hg : Δ ≤ g)
    (hη : η ≤ 1 / (256 * M ^ 4))
    (hΔ : ((1 - p) * p / M) ^ 2 ≤ Δ) :
    (1 - p) ^ 2 * η ≤ (1 / 2 - p) ^ 2 + Δ * a / (1 - p) ^ 2 := by
  have hu : 0 < 1 - p := by linarith
  have hΔ₀ : 0 ≤ Δ := (sq_nonneg _).trans hΔ
  have hterm : 0 ≤ Δ * a / (1 - p) ^ 2 := by positivity
  have hM₀ : 0 < M := by linarith
  by_cases hp' : p < 1 / 4
  · have hMp : 1 ≤ M ^ 4 := one_le_pow₀ hM
    have hden : 1 / (256 * M ^ 4) ≤ (1 : ℝ) / 256 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      linarith
    have hu₂ : (1 - p) ^ 2 ≤ 1 := by
      calc
        _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hu.le (by linarith) _
        _ = 1 := by norm_num
    have he : (1 / 16 : ℝ) ≤ (1 / 2 - p) ^ 2 := by
      calc
        _ = (1 / 4 : ℝ) ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _
    calc
      _ ≤ (1 - p) ^ 2 * (1 / 256) := mul_le_mul_of_nonneg_left (hη.trans hden) (sq_nonneg _)
      _ ≤ 1 * (1 / 256) := mul_le_mul_of_nonneg_right hu₂ (by norm_num)
      _ ≤ _ := by linarith
  · have hp₁ : 1 / 4 ≤ p := le_of_not_gt hp'
    have hp_min : (3 / 16 : ℝ) ≤ (1 - p) * p := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp₁) (sub_nonneg.mpr hp)]
    have hL : 9 / (256 * M ^ 2) ≤ Δ := by
      refine le_trans ?_ hΔ
      have hd₀ : 0 ≤ (3 / 16 : ℝ) / M := by positivity
      calc
        _ = ((3 / 16 : ℝ) / M) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ hd₀ (div_le_div_of_nonneg_right hp_min hM₀.le) _
    have hL₀ : 0 ≤ 9 / (256 * M ^ 2) := by positivity
    have h_a : 9 / (256 * M ^ 2) ≤ a := hL.trans (hg.trans hlarge.le)
    have hprod : (9 / (256 * M ^ 2)) ^ 2 ≤ Δ * a := by
      simpa [pow_two] using mul_le_mul hL h_a hL₀ hΔ₀
    have hη' : (1 - p) ^ 4 * η ≤ Δ * a := by
      calc
        _ ≤ (1 - p) ^ 4 * (1 / (256 * M ^ 4)) :=
          mul_le_mul_of_nonneg_left hη (by positivity)
        _ ≤ (3 / 4 : ℝ) ^ 4 * (1 / (256 * M ^ 4)) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hu.le (by linarith) _) (by positivity)
        _ = (9 / (256 * M ^ 2)) ^ 2 := by ring
        _ ≤ _ := hprod
    have hfin : (1 - p) ^ 2 * η ≤ Δ * a / (1 - p) ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hu)).2
      linear_combination hη'
    exact hfin.trans (le_add_of_nonneg_left (sq_nonneg _))

end InfoTheory.PaperProofs.FixFreeKraftExtensions

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.FixFreeKraftExtensions.adjacent_window_bounds,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.adjacent_loss_budget] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
