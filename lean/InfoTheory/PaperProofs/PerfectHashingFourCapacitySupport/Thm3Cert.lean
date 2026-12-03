import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.Lemma5

/-!
# Exact rational certificates for Theorem 3 (`R₄ ≤ 0.309011`)

* Tangent-line bounds for `φ_ind` and `φ_{sep,4}` on `[0, 1/2]` (`φ_{sep,4}` through its
  partial-fraction decomposition), hence for `h_w = w φ_{sep,4} + (1-w) φ_ind`.
* The coordinate Lagrangian bound `Φ_w(p) + λ (e(p) - Δ₀) ≤ B` on all of `Δ₄`, with exact
  rational `w`, `λ`, `Δ₀ = 0.029544` and `B = 2 h_w(1/4 + Δ₀/2) + 2 h_w(1/4 - Δ₀/2) < 0.30901065`.
* `RMRRW4 δ₀ < 0.30900909` for `δ₀ = 2(0.309011 - 0.029544) = 0.558934`, by exact rational
  bounds on `√(3δ₀(1-δ₀))` and on `log₂` (integer power comparisons decided by the kernel).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity
open InfoTheory.Solutions.PerfectHashingFourCapacity

namespace InfoTheory.PaperProofs.PerfectHashingFourCapacity

/-! ### Tangent lines -/

/-- `φ_ind'(t) = 1 - 6t + 6t²`. -/
noncomputable def dphiInd (t : ℝ) : ℝ := 1 - 6 * t + 6 * t ^ 2

lemma phiInd_tangent {x t : ℝ} (hx1 : x ≤ 1 / 2) (ht1 : t ≤ 1 / 2) :
    phiInd x ≤ phiInd t + dphiInd t * (x - t) := by
  have h : phiInd t + dphiInd t * (x - t) - phiInd x = (x - t) ^ 2 * (3 - 2 * x - 4 * t) := by
    unfold phiInd dphiInd; ring
  have : 0 ≤ (x - t) ^ 2 * (3 - 2 * x - 4 * t) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- Partial fractions:
`φ_{sep,4}(x) = -x²/2 - 7x/32 - 3/32 - 135/(1024(1+8x)) + 2541/(1024(11-8x))`. -/
lemma phiSep4_pf {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    phiSep4 x = -x ^ 2 / 2 - 7 * x / 32 - 3 / 32 - 135 / (1024 * (1 + 8 * x)) +
      2541 / (1024 * (11 - 8 * x)) := by
  have h1 : (1 + 8 * x) ≠ 0 := by linarith
  have h2 : (11 - 8 * x) ≠ 0 := by linarith
  unfold phiSep4
  rw [div_eq_iff (mul_ne_zero h1 h2)]
  have e1 : 135 / (1024 * (1 + 8 * x)) * ((1 + 8 * x) * (11 - 8 * x)) = 135 * (11 - 8 * x) / 1024 := by
    field_simp
  have e2 : 2541 / (1024 * (11 - 8 * x)) * ((1 + 8 * x) * (11 - 8 * x)) =
      2541 * (1 + 8 * x) / 1024 := by
    field_simp
  have : (-x ^ 2 / 2 - 7 * x / 32 - 3 / 32 - 135 / (1024 * (1 + 8 * x)) +
      2541 / (1024 * (11 - 8 * x))) * ((1 + 8 * x) * (11 - 8 * x)) =
      (-x ^ 2 / 2 - 7 * x / 32 - 3 / 32) * ((1 + 8 * x) * (11 - 8 * x)) -
        135 / (1024 * (1 + 8 * x)) * ((1 + 8 * x) * (11 - 8 * x)) +
        2541 / (1024 * (11 - 8 * x)) * ((1 + 8 * x) * (11 - 8 * x)) := by ring
  rw [this, e1, e2]
  ring

/-- `φ_{sep,4}'(t)`. -/
noncomputable def dphiSep4 (t : ℝ) : ℝ :=
  -t - 7 / 32 + 135 / (128 * (1 + 8 * t) ^ 2) + 2541 / (128 * (11 - 8 * t) ^ 2)

lemma phiSep4_tangent {x t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 / 2) : phiSep4 x ≤ phiSep4 t + dphiSep4 t * (x - t) := by
  rw [phiSep4_pf hx0 hx1, phiSep4_pf ht0 ht1]
  unfold dphiSep4
  have hu : 0 < 1 + 8 * x := by linarith
  have hv : 0 < 1 + 8 * t := by linarith
  have hu' : 7 ≤ 11 - 8 * x := by linarith
  have hv' : 7 ≤ 11 - 8 * t := by linarith
  -- convex piece `1/(1+8x)`
  have hA : 1 / (1 + 8 * t) - 8 * (x - t) / (1 + 8 * t) ^ 2 ≤ 1 / (1 + 8 * x) := by
    have : 1 / (1 + 8 * x) - (1 / (1 + 8 * t) - 8 * (x - t) / (1 + 8 * t) ^ 2) =
        64 * (x - t) ^ 2 / ((1 + 8 * x) * (1 + 8 * t) ^ 2) := by
      field_simp; ring
    have : 0 ≤ 64 * (x - t) ^ 2 / ((1 + 8 * x) * (1 + 8 * t) ^ 2) := by positivity
    linarith
  -- convex piece `1/(11-8x)`, with explicit quadratic remainder
  have hB : 1 / (11 - 8 * x) = 1 / (11 - 8 * t) + 8 * (x - t) / (11 - 8 * t) ^ 2 +
      64 * (x - t) ^ 2 / ((11 - 8 * x) * (11 - 8 * t) ^ 2) := by
    have : (11 - 8 * x) ≠ 0 := by linarith
    have : (11 - 8 * t) ≠ 0 := by linarith
    field_simp; ring
  have hC : 64 * (x - t) ^ 2 / ((11 - 8 * x) * (11 - 8 * t) ^ 2) ≤ 64 * (x - t) ^ 2 / 343 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    have : (7 : ℝ) * 7 ^ 2 ≤ (11 - 8 * x) * (11 - 8 * t) ^ 2 := by
      have h49 : (7 : ℝ) ^ 2 ≤ (11 - 8 * t) ^ 2 := by nlinarith
      exact mul_le_mul hu' h49 (by norm_num) (by linarith)
    linarith
  have e1 : 135 / (1024 * (1 + 8 * x)) = (135 / 1024) * (1 / (1 + 8 * x)) := by
    field_simp
  have e2 : 135 / (1024 * (1 + 8 * t)) = (135 / 1024) * (1 / (1 + 8 * t)) := by
    field_simp
  have e3 : 2541 / (1024 * (11 - 8 * x)) = (2541 / 1024) * (1 / (11 - 8 * x)) := by
    field_simp
  have e4 : 2541 / (1024 * (11 - 8 * t)) = (2541 / 1024) * (1 / (11 - 8 * t)) := by
    field_simp
  have e5 : 135 / (128 * (1 + 8 * t) ^ 2) = (135 / 1024) * (8 / (1 + 8 * t) ^ 2) := by
    field_simp; ring
  have e6 : 2541 / (128 * (11 - 8 * t) ^ 2) = (2541 / 1024) * (8 / (11 - 8 * t) ^ 2) := by
    field_simp; ring
  have e7 : 8 * (x - t) / (1 + 8 * t) ^ 2 = 8 / (1 + 8 * t) ^ 2 * (x - t) := by ring
  have e8 : 8 * (x - t) / (11 - 8 * t) ^ 2 = 8 / (11 - 8 * t) ^ 2 * (x - t) := by ring
  rw [e1, e2, e3, e4, e5, e6]
  rw [e7] at hA
  rw [e8] at hB
  have hsq : 0 ≤ (x - t) ^ 2 := sq_nonneg _
  nlinarith

/-- `h_w = w φ_{sep,4} + (1-w) φ_ind`. -/
noncomputable def hW (w x : ℝ) : ℝ := w * phiSep4 x + (1 - w) * phiInd x

/-- `h_w'`. -/
noncomputable def dhW (w t : ℝ) : ℝ := w * dphiSep4 t + (1 - w) * dphiInd t

lemma hW_tangent {w x t : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : hW w x ≤ hW w t + dhW w t * (x - t) := by
  have h1 := phiSep4_tangent hx0 hx1 ht0 ht1
  have h2 := phiInd_tangent hx1 ht1
  unfold hW dhW
  have := mul_le_mul_of_nonneg_left h1 hw0
  have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - w)
  nlinarith

/-! ### The Lagrangian certificate -/

/-- Coupling weight `w = 974821/2500000 ≤ 2 · 0.309011 / log₂ 3`. -/
noncomputable def wT3 : ℝ := 974821 / 2500000
/-- `Δ₀ = 0.029544`. -/
noncomputable def Delta0 : ℝ := 29544 / 1000000
/-- `t₁ = 1/4 + Δ₀/2`, `t₂ = 1/4 - Δ₀/2`. -/
noncomputable def tT1 : ℝ := 1 / 4 + 29544 / 1000000 / 2
noncomputable def tT2 : ℝ := 1 / 4 - 29544 / 1000000 / 2
/-- Lagrange multiplier `λ = h_w'(t₂) - h_w'(t₁) ≈ 0.0677933`. -/
noncomputable def lamT3 : ℝ := dhW wT3 tT2 - dhW wT3 tT1
/-- `B = 2 h_w(t₁) + 2 h_w(t₂) = g₀(Δ₀)`. -/
noncomputable def BT3 : ℝ := 2 * hW wT3 tT1 + 2 * hW wT3 tT2

/-- `Φ_w(p) = w Ψ_{sep,4}(p) + (1-w) Ψ_ind(p)`. -/
noncomputable def PhiW (w : ℝ) (p : Fin 4 → ℝ) : ℝ := w * PsiSep4 p + (1 - w) * PsiInd p

lemma PhiW_eq (w : ℝ) (p : Fin 4 → ℝ) :
    PhiW w p = ∑ a : Fin 4, if p a ≤ 1 / 2 then hW w (p a) else 0 := by
  unfold PhiW PsiSep4 PsiInd hW
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

lemma lamT3_bounds : 677933 / 10000000 ≤ lamT3 ∧ lamT3 ≤ 677934 / 10000000 := by
  unfold lamT3 dhW wT3 tT1 tT2 dphiSep4 dphiInd
  constructor <;> norm_num

lemma BT3_lt : BT3 < 30901065 / 100000000 := by
  unfold BT3 hW wT3 tT1 tT2 phiSep4 phiInd
  norm_num

/-- Case 2 constant: `h_w(x) ≤ h_w(t₃) + h_w'(t₃)(1/2 - t₃)` with `t₃ = 0.203`. -/
lemma hW_le_case2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    hW wT3 x ≤ hW wT3 (203 / 1000) + dhW wT3 (203 / 1000) * (1 / 2 - 203 / 1000) := by
  have hw0 : (0 : ℝ) ≤ wT3 := by unfold wT3; norm_num
  have hw1 : wT3 ≤ 1 := by unfold wT3; norm_num
  have h := hW_tangent (t := 203 / 1000) hw0 hw1 hx0 hx1 (by norm_num) (by norm_num)
  have hd : 0 ≤ dhW wT3 (203 / 1000) := by
    unfold dhW wT3 dphiSep4 dphiInd; norm_num
  have : dhW wT3 (203 / 1000) * (x - 203 / 1000) ≤
      dhW wT3 (203 / 1000) * (1 / 2 - 203 / 1000) :=
    mul_le_mul_of_nonneg_left (by linarith) hd
  linarith

lemma case2_const :
    0 ≤ hW wT3 (203 / 1000) + dhW wT3 (203 / 1000) * (1 / 2 - 203 / 1000) ∧
    3 * (hW wT3 (203 / 1000) + dhW wT3 (203 / 1000) * (1 / 2 - 203 / 1000)) +
      lamT3 * (1 / 2 - Delta0) ≤ BT3 := by
  unfold lamT3 BT3 hW dhW wT3 tT1 tT2 Delta0 phiSep4 phiInd dphiSep4 dphiInd
  constructor <;> norm_num

/-- **Coordinate Lagrangian bound.** For every `p ∈ Δ₄`,
`Φ_w(p) + λ (e(p) - Δ₀) ≤ B`. -/
theorem lagrangian_bound (p : Fin 4 → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hsum : ∑ a : Fin 4, p a = 1) :
    PhiW wT3 p + lamT3 * (excess p - Delta0) ≤ BT3 := by
  have hw0 : (0 : ℝ) ≤ wT3 := by unfold wT3; norm_num
  have hw1 : wT3 ≤ 1 := by unfold wT3; norm_num
  have hlam := lamT3_bounds
  rw [PhiW_eq]
  obtain ⟨a, b, hab, htop⟩ := topTwo_attained p
  obtain ⟨c, d, hcd, hdec⟩ := exists_compl_pair a b hab
  unfold excess
  rw [htop]
  by_cases hall : ∀ x : Fin 4, p x ≤ 1 / 2
  · rw [hdec (fun x => if p x ≤ 1 / 2 then hW wT3 (p x) else 0)]
    simp only [if_pos (hall _)]
    have ht10 : (0 : ℝ) ≤ tT1 := by unfold tT1; norm_num
    have ht11 : tT1 ≤ 1 / 2 := by unfold tT1; norm_num
    have ht20 : (0 : ℝ) ≤ tT2 := by unfold tT2; norm_num
    have ht21 : tT2 ≤ 1 / 2 := by unfold tT2; norm_num
    have ha := hW_tangent hw0 hw1 (hp0 a) (hall a) ht10 ht11
    have hb := hW_tangent hw0 hw1 (hp0 b) (hall b) ht10 ht11
    have hc := hW_tangent hw0 hw1 (hp0 c) (hall c) ht20 ht21
    have hd := hW_tangent hw0 hw1 (hp0 d) (hall d) ht20 ht21
    have hs := hdec p
    have hid : BT3 = 2 * hW wT3 tT1 + 2 * hW wT3 tT2 + dhW wT3 tT2 -
        2 * tT1 * dhW wT3 tT1 - 2 * tT2 * dhW wT3 tT2 - lamT3 * (1 / 2 + Delta0) := by
      unfold BT3 lamT3 tT1 tT2 Delta0; ring
    have hlin : dhW wT3 tT2 * (p a + p b + p c + p d) = dhW wT3 tT2 := by
      rw [← hs, hsum, mul_one]
    unfold lamT3 at hid ⊢
    nlinarith
  · push Not at hall
    obtain ⟨a0, ha0⟩ := hall
    obtain ⟨hcpos, hcB⟩ := case2_const
    set K := hW wT3 (203 / 1000) + dhW wT3 (203 / 1000) * (1 / 2 - 203 / 1000) with hK
    have hterm : ∀ x : Fin 4, (if p x ≤ 1 / 2 then hW wT3 (p x) else 0) ≤ K := by
      intro x
      split_ifs with hx
      · exact hW_le_case2 (hp0 x) hx
      · exact hcpos
    have hsplit : (∑ x : Fin 4, if p x ≤ 1 / 2 then hW wT3 (p x) else 0) =
        ∑ x ∈ Finset.univ.erase a0, if p x ≤ 1 / 2 then hW wT3 (p x) else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0), if_neg (not_le.2 ha0), zero_add]
    have hsum3 : (∑ x ∈ Finset.univ.erase a0, if p x ≤ 1 / 2 then hW wT3 (p x) else 0) ≤ 3 * K := by
      calc _ ≤ ∑ _x ∈ Finset.univ.erase a0, K := Finset.sum_le_sum fun x _ => hterm x
        _ = 3 * K := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ,
            Fintype.card_fin]; norm_num
    have htop1 : p a + p b ≤ 1 := by
      have := hdec p
      linarith [hp0 c, hp0 d]
    have : lamT3 * (p a + p b - 1 / 2 - Delta0) ≤ lamT3 * (1 / 2 - Delta0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hsplit]
    linarith

/-! ### MRRW1 numerics at `δ₀ = 0.558934` -/

/-- `H₄(x) = -x log₂ x - (1-x) log₂(1-x) + x log₂ 3` (bits). -/
noncomputable def H4 (x : ℝ) : ℝ := -x * log2 x - (1 - x) * log2 (1 - x) + x * log2 3

/-- `θ(δ) = 3/4 - δ/2 - √(3δ(1-δ))/2`. -/
noncomputable def thetaMRRW (δ : ℝ) : ℝ := 3 / 4 - δ / 2 - Real.sqrt (3 * δ * (1 - δ)) / 2

/-- Aaltonen's `q = 4` first linear-programming bound `R^{(4)}_{MRRW1}(δ) = H₄(θ(δ))`. -/
noncomputable def RMRRW4 (δ : ℝ) : ℝ := H4 (thetaMRRW δ)

/-- `-log₂(a/b) ≤ p/q` from `b^q ≤ a^q 2^p`. -/
lemma neg_log2_le_of_nat {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (h : b ^ q ≤ a ^ q * 2 ^ p) : -log2 ((a : ℝ) / b) ≤ (p : ℝ) / q := by
  unfold log2
  have hl2 := Real.log_pos one_lt_two
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h' : ((b ^ q : ℕ) : ℝ) ≤ ((a ^ q * 2 ^ p : ℕ) : ℝ) := Nat.cast_le.mpr h
  have h1 := Real.log_le_log (by positivity) h'
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Real.log_div haR.ne' hbR.ne', neg_div', div_le_div_iff₀ hl2 hqR]
  push_cast at h1
  nlinarith

theorem mrrw_pow1 : (1000000000 : ℕ) ^ 1971 ≤ 40538711 ^ 1971 * 2 ^ 9115 := by decide +kernel
theorem mrrw_pow2 : (125000000 : ℕ) ^ 7420 ≤ 119932661 ^ 7420 * 2 ^ 443 := by decide +kernel

/-- **Numerical part of Theorem 3, Step A.** `R^{(4)}_{MRRW1}(0.558934) < 0.30900909`. -/
theorem RMRRW4_delta0_lt : RMRRW4 (279467 / 500000) < 30900909 / 100000000 := by
  have hl2 := Real.log_pos one_lt_two
  have hs_lo : (859988576047 : ℝ) / 1000000000000 ≤
      Real.sqrt (3 * (279467 / 500000) * (1 - 279467 / 500000)) := by
    apply Real.le_sqrt_of_sq_le; norm_num
  have hs_hi : Real.sqrt (3 * (279467 / 500000) * (1 - 279467 / 500000)) ≤
      53749286003 / 62500000000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hth_lo : (40538711 : ℝ) / 1000000000 ≤ thetaMRRW (279467 / 500000) := by
    unfold thetaMRRW; linarith
  have hth_hi : thetaMRRW (279467 / 500000) ≤ 5067339 / 125000000 := by
    unfold thetaMRRW; linarith
  set θ := thetaMRRW (279467 / 500000) with hθ
  have hθpos : 0 < θ := by linarith
  -- `-log₂ θ ≤ 9115/1971`
  have hU1 : -log2 θ ≤ 9115 / 1971 := by
    have h1 := neg_log2_le_of_nat (a := 40538711) (b := 1000000000) (p := 9115) (q := 1971)
      (by norm_num) (by norm_num) (by norm_num) mrrw_pow1
    have h2 : log2 ((40538711 : ℝ) / 1000000000) ≤ log2 θ := by
      unfold log2; gcongr
    have h3 : ((40538711 : ℕ) : ℝ) / ((1000000000 : ℕ) : ℝ) = (40538711 : ℝ) / 1000000000 := by
      norm_num
    rw [h3] at h1
    have h4 : ((9115 : ℕ) : ℝ) / ((1971 : ℕ) : ℝ) = (9115 : ℝ) / 1971 := by norm_num
    rw [h4] at h1
    linarith
  -- `-log₂ (1 - θ) ≤ 443/7420`
  have hU2 : -log2 (1 - θ) ≤ 443 / 7420 := by
    have h1 := neg_log2_le_of_nat (a := 119932661) (b := 125000000) (p := 443) (q := 7420)
      (by norm_num) (by norm_num) (by norm_num) mrrw_pow2
    have h2 : log2 ((119932661 : ℝ) / 125000000) ≤ log2 (1 - θ) := by
      unfold log2; gcongr; linarith
    have h3 : ((119932661 : ℕ) : ℝ) / ((125000000 : ℕ) : ℝ) = (119932661 : ℝ) / 125000000 := by
      norm_num
    rw [h3] at h1
    have h4 : ((443 : ℕ) : ℝ) / ((7420 : ℕ) : ℝ) = (443 : ℝ) / 7420 := by norm_num
    rw [h4] at h1
    linarith
  have hU3 := log2_three_lt
  have hlogθ_nn : 0 ≤ -log2 θ := by
    have : log2 θ ≤ 0 := by
      unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hθpos.le (by linarith))
        hl2.le
    linarith
  have hlog1θ_nn : 0 ≤ -log2 (1 - θ) := by
    have : log2 (1 - θ) ≤ 0 := by
      unfold log2; exact div_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos (by linarith) (by linarith)) hl2.le
    linarith
  have hl3 : 0 ≤ log2 3 := by linarith [three_halves_lt_log2_three]
  have t1 : θ * (-log2 θ) ≤ (5067339 / 125000000) * (9115 / 1971) :=
    mul_le_mul hth_hi hU1 hlogθ_nn (by norm_num)
  have t2 : (1 - θ) * (-log2 (1 - θ)) ≤ (1 - 40538711 / 1000000000) * (443 / 7420) :=
    mul_le_mul (by linarith) hU2 hlog1θ_nn (by norm_num)
  have t3 : θ * log2 3 ≤ (5067339 / 125000000) * (24727 / 15601) :=
    mul_le_mul hth_hi hU3.le hl3 (by norm_num)
  unfold RMRRW4 H4
  rw [← hθ]
  nlinarith

end InfoTheory.PaperProofs.PerfectHashingFourCapacity
