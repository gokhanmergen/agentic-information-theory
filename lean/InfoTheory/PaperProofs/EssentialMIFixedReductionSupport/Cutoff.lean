import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Geometric bin separation and the size of the discarded sparse prefix. -/

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

/-- A gap of `H * B + 1` bins at ratio `1 + 1/B` ensures that the mass
of `r` light rows occupies at most a prescribed fraction of the anchor mass. -/
theorem exists_sparse_bin_cutoff (r : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ H : ℕ, ∀ B : ℕ, 1 ≤ B →
      (r : ℝ) * ((1 + 1 / (B : ℝ))⁻¹) ^ (H * B) ≤ κ := by
  obtain ⟨H, hH⟩ := pow_unbounded_of_one_lt ((r : ℝ) / κ) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨H, fun B hB => ?_⟩
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (zero_lt_one.trans_le hB)
  let β : ℝ := 1 + 1 / (B : ℝ)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hb : (2 : ℝ) ≤ β ^ B := by
    have hnonneg : 0 ≤ 1 / (B : ℝ) := by positivity
    have h := one_add_mul_le_pow (a := 1 / (B : ℝ)) (by linarith) B
    have heq : 1 + (B : ℝ) * (1 / (B : ℝ)) = 2 := by
      field_simp
      norm_num
    simpa only [heq] using h
  have hp : (2 : ℝ) ^ H ≤ β ^ (H * B) := by
    rw [Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hb H
  change (r : ℝ) * β⁻¹ ^ (H * B) ≤ κ
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hβ _)]
  have h := (div_lt_iff₀ hκ).mp (hH.trans_le hp)
  linarith

theorem sparse_bin_discard_le (H r B : ℕ) (hB : 1 ≤ B) :
    (((H * B + 1) * (B - 1) + r - 1 : ℕ) : ℝ) ≤
      ((H : ℝ) + r + 1) * (B : ℝ) ^ 2 := by
  have hNat :
      (H * B + 1) * (B - 1) + r - 1 ≤ (H * B + 1) * B + r := by
    have h : (H * B + 1) * (B - 1) ≤ (H * B + 1) * B :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hb₂ : (B : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
  have hr₂ : (r : ℝ) ≤ (r : ℝ) * (B : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (show 0 ≤ (B : ℝ) ^ 2 - 1 by nlinarith)]
  calc
    _ ≤ (((H * B + 1) * B + r : ℕ) : ℝ) := by exact_mod_cast hNat
    _ ≤ _ := by push_cast; nlinarith only [hb₂, hr₂]

/-- A geometric bin separation bounds the ratio of light and heavy masses. -/
theorem geometric_sparse_mass_le {a x y : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    {i j h : ℕ} (hh : 0 < h) (hij : i + h ≤ j)
    (hx : a ^ (i + 1) ≤ x) (hy : y ≤ a ^ j) :
    y ≤ a ^ (h - 1) * x := by
  calc
    _ ≤ a ^ j := hy
    _ ≤ a ^ (i + h) := pow_le_pow_of_le_one ha ha' hij
    _ = a ^ (h - 1) * a ^ (i + 1) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (pow_nonneg ha _)

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``exists_sparse_bin_cutoff, ``sparse_bin_discard_le, ``geometric_sparse_mass_le] do
    let axioms ← collectAxioms thm
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {thm}"

end InfoTheory.PaperProofs.EssentialMIFixedReduction
