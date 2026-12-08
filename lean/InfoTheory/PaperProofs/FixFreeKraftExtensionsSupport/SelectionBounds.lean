import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Scalar bounds for the partially filled row and column. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

private def phi (e x : ℚ) : ℚ :=
  e ^ 2 + (1 / 2 + e) * (1 / 2 - 3 * e) * x + 2 * e * x ^ 2

private theorem phi_ge_small {e M x : ℚ} (he : 0 ≤ e) (he1 : e ≤ 1 / 2)
    (hM : 4 ≤ M) (hp : 1 / M ≤ 1 / 2 - e) (hx : 0 ≤ x) (hxe : x ≤ 2 * e) :
    (2 * e - x) ^ 2 / M ≤ phi e x := by
  have hsq := sq_nonneg (2 * e - x)
  have hfactor (r : ℚ) (hr : 1 / M ≤ r) :
      (2 * e - x) ^ 2 / M ≤ r * (2 * e - x) ^ 2 := by
    rw [div_eq_mul_one_div]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hr hsq
  have hfour : 1 / M ≤ (1 / 4 : ℚ) :=
    (div_le_div_iff_of_pos_left (by norm_num) (by linarith) (by norm_num)).2 hM
  by_cases h1 : e ≤ 1 / 6
  · have hφ : e ^ 2 ≤ phi e x := by
      unfold phi
      have hprod := mul_nonneg
        (mul_nonneg (by linarith : 0 ≤ 1 / 2 + e) (by linarith : 0 ≤ 1 / 2 - 3 * e)) hx
      have hquad := mul_nonneg he (sq_nonneg x)
      linarith
    have hbound : (1 / 4 : ℚ) * (2 * e - x) ^ 2 ≤ e ^ 2 := by
      nlinarith [mul_nonneg hx (show 0 ≤ 4 * e - x by linarith)]
    exact (hfactor (1 / 4) hfour).trans (hbound.trans hφ)
  by_cases h2 : e ≤ 1 / 4
  · have hh : (1 / 4 : ℚ) * (2 * e - x) ^ 2 ≤ phi e x := by
      have hv : 0 ≤ (1 / 4 - 3 * e ^ 2) * x :=
        mul_nonneg (by nlinarith [mul_nonneg he (sub_nonneg.mpr h2)]) hx
      have ht : 0 ≤ (2 * e - 1 / 4) * x ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg x)
      unfold phi
      nlinarith
    exact (hfactor (1 / 4) hfour).trans hh
  let p : ℚ := 1 / 2 - e
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp4 : p ≤ 1 / 4 := by dsimp [p]; linarith
  let A : ℚ := 1 - 3 * p
  let B : ℚ := -1 + 6 * p - 7 * p ^ 2
  let C : ℚ := (1 / 2 - p) ^ 2 * (1 - 4 * p)
  have hA : 0 < A := by dsimp [A]; linarith
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (by linarith)
  have hEq : phi e x - p * (2 * e - x) ^ 2 = A * x ^ 2 + B * x + C := by
    dsimp [phi, A, B, C, p]
    ring
  have hPoly : 0 ≤ A * x ^ 2 + B * x + C := by
    by_cases hp7 : 7 / 30 ≤ p
    · have hB : 0 ≤ B := by
        dsimp [B]
        nlinarith [mul_nonneg (sub_nonneg.mpr hp7) (show 0 ≤ 6 - 7 * (p + 7 / 30) by linarith)]
      exact add_nonneg (add_nonneg (mul_nonneg hA.le (sq_nonneg x)) (mul_nonneg hB hx)) hC
    · have hlo : (8 / 15 : ℚ) * (1 / 15) ≤ (1 - 2 * p) * (1 - 4 * p) := by
        apply mul_le_mul (by linarith) (by linarith) (by norm_num)
        linarith
      have hp3 : p ^ 3 ≤ (7 / 30 : ℚ) ^ 3 := pow_le_pow_left₀ hp0 (by linarith) _
      have hd : 0 ≤ 4 * A * C - B ^ 2 := by
        have hid : 4 * A * C - B ^ 2 = p * ((1 - 2 * p) * (1 - 4 * p) - p ^ 3) := by
          dsimp [A, B, C]
          ring
        rw [hid]
        exact mul_nonneg hp0 (by linarith)
      have hcomplete :
          (2 * A * x + B) ^ 2 + (4 * A * C - B ^ 2) =
            4 * A * (A * x ^ 2 + B * x + C) := by ring
      have hmul : 0 ≤ 4 * A * (A * x ^ 2 + B * x + C) := by
        rw [← hcomplete]
        exact add_nonneg (sq_nonneg _) hd
      exact nonneg_of_mul_nonneg_right hmul (by positivity)
  exact (hfactor p hp).trans (by linarith)

private theorem phi_ge_large {e M x : ℚ} (he : 0 ≤ e) (he1 : e ≤ 1 / 2)
    (hM : 4 ≤ M) (hp : 1 / M ≤ 1 / 2 - e) (hxe : 2 * e ≤ x) :
    0 ≤ phi e x := by
  have h0 := phi_ge_small he he1 hM hp (x := 2 * e) (by linarith) le_rfl
  have h0' : 0 ≤ phi e (2 * e) := by simpa using h0
  have hA : 0 ≤ 5 * e ^ 2 - e + 1 / 4 := by nlinarith [sq_nonneg (e - 1 / 10)]
  have hB : 0 ≤ 2 * e * (x - 2 * e) := mul_nonneg (by positivity) (by linarith)
  have hdiff : 0 ≤ (x - 2 * e) * (5 * e ^ 2 - e + 1 / 4 + 2 * e * (x - 2 * e)) :=
    mul_nonneg (by linarith) (add_nonneg hA hB)
  have hid : phi e x - phi e (2 * e) =
      (x - 2 * e) * (5 * e ^ 2 - e + 1 / 4 + 2 * e * (x - 2 * e)) := by
    unfold phi
    ring
  linarith

/-- The overlap contributed by complete rows and columns and one partial row-column
cross covers the required residual loss. Here x is the completed fraction, y is
the partial mass, e is 1/2 minus the old Kraft sum, and M is the number of blocks. -/
theorem sharedBlock_scalar_bound {e M x y : ℚ} (he : 0 ≤ e) (he1 : e ≤ 1 / 2)
    (hM : 4 ≤ M) (hp : 1 / M ≤ 1 / 2 - e) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * e * (2 * (1 / 2 + e) * x - x ^ 2 + y) - e ^ 2 ≤
      x * (1 / 2 + e) ^ 2 + x * y + M / 4 * y ^ 2 := by
  have hid : x * (1 / 2 + e) ^ 2 + x * y + M / 4 * y ^ 2 -
      (2 * e * (2 * (1 / 2 + e) * x - x ^ 2 + y) - e ^ 2) =
      phi e x + (x - 2 * e) * y + M / 4 * y ^ 2 := by
    unfold phi
    ring
  by_cases hxe : x ≤ 2 * e
  · have hf := phi_ge_small he he1 hM hp hx hxe
    have hpos : 0 ≤ M / 4 * (y - 2 * (2 * e - x) / M) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hM0 : M ≠ 0 := by linarith
    have hsq : M / 4 * (y - 2 * (2 * e - x) / M) ^ 2 =
        (2 * e - x) ^ 2 / M + (x - 2 * e) * y + M / 4 * y ^ 2 := by
      field_simp
      ring
    rw [hsq] at hpos
    linarith
  · have hf := phi_ge_large he he1 hM hp (by linarith : 2 * e ≤ x)
    have ht : 0 ≤ (x - 2 * e) * y := mul_nonneg (by linarith) hy
    have hquad : 0 ≤ M / 4 * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.FixFreeKraftExtensions
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"

end InfoTheory.PaperProofs.FixFreeKraftExtensions
