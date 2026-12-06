import InfoTheory.Solutions.MacWithFeedbackSupport.RationalLog
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

/-- Integer endpoints in the numerical certificate are measured in units of `2⁻⁴⁰`. -/
def dyadicScale : ℕ := 2 ^ 40

theorem dyadicScale_pos : 0 < dyadicScale := by decide

private def scaledTaylorTerm (p q i : ℕ) : ℕ :=
  let n := 2 * i + 1
  (2 * dyadicScale * (p - q) ^ n) / ((p + q) ^ n * n)

/-- Lower bound on the natural logarithm, on the normalized range `1 ≤ p/q ≤ 2`. Each
Taylor term is rounded separately, so the accumulator uses no rational division. -/
def scaledLnLower (p q : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 13, scaledTaylorTerm p q i

private theorem floor_quotient_bounds (a b : ℕ) (hb : 0 < b) :
    (a / b : ℕ) ≤ (a : ℝ) / (b : ℝ) ∧ (a : ℝ) / (b : ℝ) ≤ (a / b : ℕ) + 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hb']
    exact_mod_cast Nat.div_mul_le_self a b
  · rw [div_le_iff₀ hb']
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ a hb).le :
      a ≤ (a / b + 1) * b)

private theorem scaledTaylorTerm_bounds {p q : ℕ} (hpq : q ≤ p) (hq : 0 < q) (i : ℕ) :
    let n := 2 * i + 1
    let z := (((p : ℝ) / q) - 1) / (((p : ℝ) / q) + 1)
    (scaledTaylorTerm p q i : ℝ) ≤ (dyadicScale : ℝ) * (2 * z ^ n / (n : ℝ)) ∧
      (dyadicScale : ℝ) * (2 * z ^ n / (n : ℝ)) ≤ (scaledTaylorTerm p q i : ℝ) + 1 := by
  dsimp only
  let n := 2 * i + 1
  have hn : 0 < n := by dsimp [n]; omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hsum : (0 : ℝ) < (p : ℝ) + q := by positivity
  have hz : (((p : ℝ) / q) - 1) / (((p : ℝ) / q) + 1) =
      ((p : ℝ) - q) / ((p : ℝ) + q) := by
    field_simp [hq'.ne', hsum.ne']
  have hden : 0 < (p + q) ^ n * n := Nat.mul_pos (pow_pos (by omega) _) hn
  have h := floor_quotient_bounds (2 * dyadicScale * (p - q) ^ n) ((p + q) ^ n * n) hden
  push_cast [Nat.cast_sub hpq] at h
  rw [hz, div_pow]
  change _ ≤ _ ∧ _ ≤ _
  convert h using 2 <;> dsimp [scaledTaylorTerm, n] <;> simp only [div_div, ← mul_div_assoc] <;> ring

/-- The thirteen floors lose at most thirteen units. The Taylor remainder loses at most
one additional unit on `[1, 2]`. These bounds are independent of the input denominator. -/
theorem scaledLn_bounds {p q : ℕ} (hq : 0 < q) (hlo : q ≤ p) (hhi : p ≤ 2 * q) :
    (scaledLnLower p q : ℝ) ≤ (dyadicScale : ℝ) * Real.log ((p : ℝ) / q) ∧
      (dyadicScale : ℝ) * Real.log ((p : ℝ) / q) ≤ (scaledLnLower p q : ℝ) + 14 := by
  let x : ℝ := (p : ℝ) / q
  let z := (x - 1) / (x + 1)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hx₁ : 1 ≤ x := (one_le_div hq').2 (by exact_mod_cast hlo)
  have hx₂ : x ≤ 2 := (div_le_iff₀ hq').2 (by exact_mod_cast hhi)
  have hz₀ : 0 ≤ z := div_nonneg (sub_nonneg.mpr hx₁) (by linarith)
  have hz₁ : z ≤ (1 : ℝ) / 3 := (div_le_iff₀ (by linarith : 0 < x + 1)).2 (by linarith)
  have hS : (0 : ℝ) ≤ dyadicScale := Nat.cast_nonneg _
  have hloSum : (scaledLnLower p q : ℝ) ≤ (dyadicScale : ℝ) * logPartial 13 x := by
    simp only [scaledLnLower, Nat.cast_sum, logPartial, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [← mul_div_assoc, ← mul_assoc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, x] using (scaledTaylorTerm_bounds hlo hq i).1
  have hhiSum : (dyadicScale : ℝ) * logPartial 13 x ≤ (scaledLnLower p q : ℝ) + 13 := by
    have ht := Finset.sum_le_sum (s := Finset.range 13) fun i _ => (scaledTaylorTerm_bounds hlo hq i).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_one] at ht
    simp only [scaledLnLower, Nat.cast_sum, logPartial, Finset.mul_sum]
    simpa only [← mul_div_assoc, ← mul_assoc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, x] using ht
  have hz₂ : z ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ hz₀ hz₁ _
  have htail : (dyadicScale : ℝ) * logTail 13 x ≤ 1 := by
    have hrem : 2 * z ^ 27 / (1 - z ^ 2) ≤ 2 * ((1 : ℝ) / 3) ^ 27 / (8 / 9) := by
      refine div_le_div₀ (by positivity) ?_ (by norm_num) ?_
      · gcongr
      · linarith
    calc
      _ = (dyadicScale : ℝ) * (2 * z ^ 27 / (1 - z ^ 2)) := rfl
      _ ≤ (dyadicScale : ℝ) * (2 * ((1 : ℝ) / 3) ^ 27 / (8 / 9)) :=
        mul_le_mul_of_nonneg_left hrem hS
      _ ≤ 1 := by norm_num [dyadicScale]
  obtain ⟨hlog₁, hlog₂⟩ := log_mem_bounds 13 hx₁
  exact ⟨hloSum.trans (mul_le_mul_of_nonneg_left hlog₁ hS), by
    have h := mul_le_mul_of_nonneg_left hlog₂ hS
    rw [mul_add] at h
    linarith⟩

private def scaledLn2 : ℕ := scaledLnLower 2 1

private theorem scaledLn2_pos : 0 < scaledLn2 := by decide +kernel

private def normalizedLog2Lower (p q : ℕ) : ℕ :=
  dyadicScale * scaledLnLower p q / (scaledLn2 + 14)

private def normalizedLog2Upper (p q : ℕ) : ℕ :=
  dyadicScale * (scaledLnLower p q + 14) / scaledLn2 + 1

private theorem normalizedLog2_bounds {p q : ℕ} (hq : 0 < q) (hlo : q ≤ p) (hhi : p ≤ 2 * q) :
    (normalizedLog2Lower p q : ℝ) ≤ (dyadicScale : ℝ) * log2 ((p : ℝ) / q) ∧
      (dyadicScale : ℝ) * log2 ((p : ℝ) / q) ≤ (normalizedLog2Upper p q : ℝ) := by
  have hln := scaledLn_bounds hq hlo hhi
  have h₂ : (scaledLn2 : ℝ) ≤ (dyadicScale : ℝ) * Real.log 2 ∧
      (dyadicScale : ℝ) * Real.log 2 ≤ (scaledLn2 : ℝ) + 14 := by
    simpa only [scaledLn2, Nat.cast_one, Nat.cast_ofNat, div_one] using scaledLn_bounds
      (p := 2) (q := 1) (by decide) (by decide) (by decide)
  have hS : (0 : ℝ) < dyadicScale := by exact_mod_cast dyadicScale_pos
  have hln₂ : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbase : (0 : ℝ) < scaledLn2 := by exact_mod_cast scaledLn2_pos
  have hnorm : 0 ≤ Real.log ((p : ℝ) / q) :=
    Real.log_nonneg ((one_le_div (by exact_mod_cast hq)).2 (by exact_mod_cast hlo))
  have hcancel :
      (dyadicScale : ℝ) * ((dyadicScale : ℝ) * Real.log ((p : ℝ) / q)) /
          ((dyadicScale : ℝ) * Real.log 2) =
        (dyadicScale : ℝ) * log2 ((p : ℝ) / q) := by
    unfold log2
    field_simp
  constructor
  · have h := (floor_quotient_bounds (dyadicScale * scaledLnLower p q) (scaledLn2 + 14)
        (by omega)).1
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at h
    apply h.trans
    rw [← hcancel]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hln.1 hS.le)
      (mul_pos hS hln₂) h₂.2
  · have h := (floor_quotient_bounds (dyadicScale * (scaledLnLower p q + 14)) scaledLn2
        scaledLn2_pos).2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at h
    unfold normalizedLog2Upper
    push_cast
    rw [← hcancel]
    exact (div_le_div₀ (mul_nonneg hS.le (by positivity))
      (mul_le_mul_of_nonneg_left hln.2 hS.le) hbase h₂.1).trans h

/-- The normalization exponent of a positive rational probability. -/
def logNormalization (p q : ℕ) : ℕ :=
  let k := q.log2 - p.log2
  if p * 2 ^ k < q then k + 1 else k

private theorem logNormalization_bounds {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    q ≤ p * 2 ^ logNormalization p q ∧ p * 2 ^ logNormalization p q ≤ 2 * q := by
  have hq := hp.trans_le hpq
  let k := q.log2 - p.log2
  have hlog : p.log2 ≤ q.log2 :=
    (Nat.le_log2 hq.ne').2 ((Nat.log2_self_le hp.ne').trans hpq)
  have hk : p.log2 + k = q.log2 := by dsimp [k]; omega
  have hp₂ := (Nat.log2_eq_iff hp.ne').1 rfl
  have hq₂ := (Nat.log2_eq_iff hq.ne').1 rfl
  have hl : q ≤ 2 * (p * 2 ^ k) := hq₂.2.le.trans (by
    calc
      2 ^ (q.log2 + 1) = 2 * (2 ^ p.log2 * 2 ^ k) := by rw [← pow_add, hk, pow_succ, mul_comm]
      _ ≤ 2 * (p * 2 ^ k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp₂.1))
  have hu : p * 2 ^ k ≤ 2 * q := (Nat.mul_le_mul_right _ hp₂.2.le).trans (by
    calc
      2 ^ (p.log2 + 1) * 2 ^ k = 2 * 2 ^ q.log2 := by
        rw [← pow_add, show p.log2 + 1 + k = q.log2 + 1 by omega, pow_succ, mul_comm]
      _ ≤ 2 * q := Nat.mul_le_mul_left _ hq₂.1)
  unfold logNormalization
  change q ≤ p * 2 ^ (if p * 2 ^ k < q then k + 1 else k) ∧ _
  by_cases h : p * 2 ^ k < q
  · rw [ite_eq_left h, pow_succ, ← mul_assoc, mul_comm _ (2 : ℕ)]
    exact ⟨hl, Nat.mul_le_mul_left _ h.le⟩
  · rw [ite_eq_right h]
    exact ⟨le_of_not_gt h, hu⟩

/-- Dyadic integer lower and upper endpoints for the base-two logarithm of a probability. -/
def scaledLog2Bounds (p q : ℕ) : ℤ × ℤ :=
  let k := logNormalization p q
  let a := p * 2 ^ k
  ((normalizedLog2Lower a q : ℤ) - (k : ℤ) * dyadicScale,
    (normalizedLog2Upper a q : ℤ) - (k : ℤ) * dyadicScale)

theorem scaledLog2Bounds_sound {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    ((scaledLog2Bounds p q).1 : ℝ) ≤ (dyadicScale : ℝ) * log2 ((p : ℝ) / q) ∧
      (dyadicScale : ℝ) * log2 ((p : ℝ) / q) ≤ ((scaledLog2Bounds p q).2 : ℝ) := by
  let k := logNormalization p q
  let a := p * 2 ^ k
  have hq := hp.trans_le hpq
  obtain ⟨hl, hu⟩ := logNormalization_bounds hp hpq
  have h := normalizedLog2_bounds hq hl hu
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ha : (0 : ℝ) < a := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    dsimp [a]
    push_cast
    positivity
  have hnorm : (p : ℝ) / q = (2 : ℝ) ^ (-(k : ℤ)) * ((a : ℝ) / q) := by
    rw [zpow_neg, zpow_natCast]
    dsimp [a]
    push_cast
    field_simp
  rw [log2_scale (-(k : ℤ)) (div_pos ha hq') hnorm]
  unfold scaledLog2Bounds
  dsimp only
  push_cast
  constructor <;> linarith only [h.1, h.2]

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.scaledLn_bounds,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.scaledLog2Bounds_sound] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
