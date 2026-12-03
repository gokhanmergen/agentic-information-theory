import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InfoTheory.Solutions.LinearNetworkCodingGapSupport

private theorem vertexCountLower (a : ℕ) (ha : 2 ≤ a) :
    a ^ (a ^ 2) ≤ Nat.choose ((a ^ 2) ^ 2) (a ^ 2) := by
  let k := a ^ 2
  change a ^ k ≤ (k ^ 2).choose k
  have hk : a + 1 ≤ k := by
    have h := Nat.mul_le_mul_right a ha
    dsimp [k]
    rw [pow_two]
    omega
  have hbase : a * k ≤ k ^ 2 + 1 - k := by
    have h := Nat.mul_le_mul_right k hk
    rw [Nat.add_mul, one_mul, ← pow_two] at h
    omega
  have hmul : a ^ k * k.factorial ≤ (k ^ 2).choose k * k.factorial := calc
    a ^ k * k.factorial ≤ a ^ k * k ^ k :=
      Nat.mul_le_mul_left _ (Nat.factorial_le_pow k)
    _ = (a * k) ^ k := (mul_pow _ _ _).symm
    _ ≤ (k ^ 2 + 1 - k) ^ k := Nat.pow_le_pow_left hbase _
    _ ≤ (k ^ 2).descFactorial k := Nat.pow_sub_le_descFactorial _ _
    _ = (k ^ 2).choose k * k.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos k)

private theorem rankBudget {a R : ℕ} (ha : 2 ≤ a)
    (hR : R ≤ (3 * a + 1) * ((a ^ 2) ^ 2) ^ (3 * a)) :
    18 * R ^ 2 ≤ a ^ (30 * a + 15) := by
  have ha₀ : 0 < a := by omega
  have ha₂ : 4 ≤ a ^ 2 := by
    exact Nat.pow_le_pow_left ha 2
  have hsize : 3 * a + 1 ≤ a ^ 3 := by
    calc
      3 * a + 1 ≤ 4 * a := by omega
      _ ≤ a ^ 2 * a := Nat.mul_le_mul_right _ ha₂
      _ = a ^ 3 := rfl
  have hR' : R ≤ a ^ (12 * a + 3) := calc
    R ≤ (3 * a + 1) * ((a ^ 2) ^ 2) ^ (3 * a) := hR
    _ ≤ a ^ 3 * ((a ^ 2) ^ 2) ^ (3 * a) := Nat.mul_le_mul_right _ hsize
    _ = a ^ (12 * a + 3) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega
  have h18 : 18 ≤ a ^ 5 := calc
    18 ≤ 2 ^ 5 := by decide
    _ ≤ a ^ 5 := Nat.pow_le_pow_left ha _
  calc
    18 * R ^ 2 ≤ a ^ 5 * (a ^ (12 * a + 3)) ^ 2 :=
      Nat.mul_le_mul h18 (Nat.pow_le_pow_left hR' _)
    _ = a ^ (24 * a + 11) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ a ^ (30 * a + 15) := Nat.pow_le_pow_right ha₀ (by omega)

/-- For every positive exponent slack, the graph construction can be made arbitrarily
large while its rank budget is small enough to guarantee the requested capacity gap. -/
theorem growth (ε : ℝ) (hε : 0 < ε) (V₀ : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧
      let k := a ^ 2
      let m := k ^ 2
      let D := 3 * a
      let N := m.choose k
      let V := 4 * N + 2
      V₀ ≤ V ∧ 0 < V ∧
        ∀ R : ℕ, 0 < R → R ≤ (D + 1) * m ^ D →
          (V : ℝ) ^ (1 - ε) * ((R : ℝ) / (N : ℝ)) ≤ 1 / (3 * (R : ℝ)) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hK₀ : 0 < (K : ℝ) := (div_pos zero_lt_one hε).trans hK
  have hKε : (K : ℝ)⁻¹ ≤ ε := by
    rw [← one_div]
    exact (one_div_le hK₀ hε).2 hK.le
  let a := 45 * K + V₀ + 2
  have ha : 2 ≤ a := by dsimp [a]; omega
  let k := a ^ 2
  let N := (k ^ 2).choose k
  let V := 4 * N + 2
  have hNlower : a ^ k ≤ N := vertexCountLower a ha
  have hak : a ≤ a ^ k := by
    have hk : 0 < k := Nat.pow_pos (by omega : 0 < a)
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < a) (show 1 ≤ k by omega)
  have hN₀ : 0 < N := by have := hak.trans hNlower; omega
  have hsize : V₀ ≤ V := by
    have hVa : V₀ ≤ a := by dsimp [a]; omega
    have hVN : N ≤ V := by dsimp [V]; omega
    exact hVa.trans (hak.trans (hNlower.trans hVN))
  refine ⟨a, ha, hsize, by change 0 < V; unfold V; omega, ?_⟩
  intro R hR₀ hR
  change (V : ℝ) ^ (1 - ε) * ((R : ℝ) / (N : ℝ)) ≤ 1 / (3 * (R : ℝ))
  have hexp : (30 * a + 15) * K ≤ k := by
    have hcoef : 30 * a + 15 ≤ 45 * a := by omega
    have hKa : 45 * K ≤ a := by dsimp [a]; omega
    calc
      (30 * a + 15) * K ≤ (45 * a) * K := Nat.mul_le_mul_right _ hcoef
      _ = a * (45 * K) := by ring
      _ ≤ a * a := Nat.mul_le_mul_left _ hKa
      _ = k := by simp [k, pow_two]
  have hpow : (18 * R ^ 2) ^ K ≤ N := calc
    (18 * R ^ 2) ^ K ≤ (a ^ (30 * a + 15)) ^ K :=
      Nat.pow_le_pow_left (rankBudget ha hR) _
    _ = a ^ ((30 * a + 15) * K) := (pow_mul _ _ _).symm
    _ ≤ a ^ k := Nat.pow_le_pow_right (by omega) hexp
    _ ≤ N := hNlower
  have hV₁ : 1 ≤ (V : ℝ) := by exact_mod_cast (by dsimp [V]; omega : 1 ≤ V)
  have hV₀ : 0 < (V : ℝ) := zero_lt_one.trans_le hV₁
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN₀
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast hR₀
  have hNV : (N : ℝ) ≤ (V : ℝ) := by exact_mod_cast (by dsimp [V]; omega : N ≤ V)
  have hVN : (V : ℝ) ≤ 6 * (N : ℝ) := by
    exact_mod_cast (by dsimp [V]; omega : V ≤ 6 * N)
  have hreal : (18 * (R : ℝ) ^ 2) ^ K ≤ (N : ℝ) := by exact_mod_cast hpow
  have hroot : 18 * (R : ℝ) ^ 2 ≤ (V : ℝ) ^ ε := calc
    18 * (R : ℝ) ^ 2 = ((18 * (R : ℝ) ^ 2) ^ K) ^ ((K : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast (18 * (R : ℝ) ^ (2 : ℕ)) K,
        ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ hK₀.ne', Real.rpow_one]
    _ ≤ (N : ℝ) ^ ((K : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) hreal (by positivity)
    _ ≤ (V : ℝ) ^ ((K : ℝ)⁻¹) :=
      Real.rpow_le_rpow hNpos.le hNV (by positivity)
    _ ≤ (V : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hV₁ hKε
  have hprod : (V : ℝ) ^ (1 - ε) * (18 * (R : ℝ) ^ 2) ≤ 6 * (N : ℝ) :=
    calc
      _ ≤ (V : ℝ) ^ (1 - ε) * (V : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hV₀.le _)
      _ = (V : ℝ) := by rw [← Real.rpow_add hV₀, sub_add_cancel, Real.rpow_one]
      _ ≤ _ := hVN
  rw [le_div_iff₀ (show 0 < 3 * (R : ℝ) by positivity)]
  rw [mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hNpos, one_mul]
  linarith only [hprod]

end InfoTheory.Solutions.LinearNetworkCodingGapSupport
