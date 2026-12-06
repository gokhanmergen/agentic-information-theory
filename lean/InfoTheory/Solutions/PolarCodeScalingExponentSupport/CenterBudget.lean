import InfoTheory.Solutions.PolarCodeScalingExponentSupport.PowerBounds
import InfoTheory.Solutions.RelayChannelSupport.ChongMotaniInequalities

/-! The entropy losses after truncation and prefix hashing vanish faster than powers. -/

open Filter
open scoped Topology

namespace InfoTheory.Solutions.PolarCodeScalingExponent

noncomputable abbrev surprisalConstant : ℝ := 68 * Real.exp (1 / 2)

noncomputable def centerThreshold (w : ℝ) : ℝ := Real.exp (-w / 4)

noncomputable def centerDiscardBound (x w : ℝ) : ℝ :=
  2 * Real.exp (-(w ^ 2) / (4 * x * surprisalConstant))

/-- The left-side loss and the right-side Fano bound are eventually
smaller than any prescribed inverse power of the kernel size. -/
theorem eventually_center_budget {β : ℝ} (hβ : β < 1 / 2) (D : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      let w := x ^ (1 - β)
      let t := centerThreshold w
      let A := centerDiscardBound x w
      t + A ≤ 1 / 2 ∧
      ((1 + x * Real.log 2) / Real.log 2) * (t + 2 * A) ≤ x ^ (-(D : ℝ)) ∧
      binaryEntropy (t + A) + (t + A) * x ≤ x ^ (-(D : ℝ)) := by
  let p : ℝ := -(D : ℝ) - 1
  let C : ℝ := 1 + 1 / Real.log 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC' : 1 ≤ C := by dsimp only [C]; linarith [one_div_pos.mpr hl]
  have hc : 0 < 1 / (4 * surprisalConstant) := by positivity
  have hw : 0 < 1 - β := by linarith
  have hc' : 0 < 1 - 2 * β := by linarith
  filter_upwards [
    eventually_mul_exp_neg_rpow_le hw (by norm_num : (0 : ℝ) < 1 / 4)
      (by positivity : 0 < 1 / (64 * C)) 1 (2 * p),
    eventually_mul_exp_neg_rpow_le hc' hc
      (by positivity : 0 < 1 / (64 * C)) 2 (2 * p),
    eventually_ge_atTop (1 : ℝ)] with x ht hA hx
  let w := x ^ (1 - β)
  let t := centerThreshold w
  let A := centerDiscardBound x w
  let X := x ^ p
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hX : 0 < X := Real.rpow_pos_of_pos hx₀ _
  have hX₁ : X ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by dsimp only [p]; linarith only [Nat.cast_nonneg (α := ℝ) D])
  have hsquare : x ^ (2 * p) = X ^ 2 := by
    rw [← Real.rpow_natCast]
    change x ^ (2 * p) = (x ^ p) ^ ((2 : ℕ) : ℝ)
    rw [← Real.rpow_mul hx₀.le]
    norm_num [mul_comm p]
  have ht' : t ≤ (1 / (64 * C)) * X ^ 2 := by
    dsimp only [t, centerThreshold, w]
    rw [show -(x ^ (1 - β)) / 4 = -(1 / 4) * x ^ (1 - β) by ring]
    rwa [one_mul, hsquare] at ht
  have hA' : A ≤ (1 / (64 * C)) * X ^ 2 := by
    dsimp only [A, centerDiscardBound, w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.le, show (1 - β) * ((2 : ℕ) : ℝ) = (1 - 2 * β) + 1 by
      push_cast
      ring, Real.rpow_add hx₀, Real.rpow_one]
    have hh : -(x ^ (1 - 2 * β) * x) / (4 * x * surprisalConstant) =
        -(1 / (4 * surprisalConstant)) * x ^ (1 - 2 * β) := by
      field_simp [hx₀.ne', Real.exp_ne_zero]
    rw [hh]
    rwa [hsquare] at hA
  have h₀ : 0 ≤ t + A := add_nonneg (Real.exp_nonneg _) (by dsimp only [A, centerDiscardBound]; positivity)
  have hCden : 1 / (64 * C) ≤ 1 / 64 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [hC']
  have hE : t + A ≤ X ^ 2 / 32 := by
    have hh := mul_le_mul_of_nonneg_right hCden (sq_nonneg X)
    linarith only [ht', hA', hh]
  have hXsq : X ^ 2 ≤ X := by nlinarith [mul_nonneg hX.le (sub_nonneg.mpr hX₁)]
  have hhalf : t + A ≤ 1 / 2 := by linarith only [hE, hXsq, hX₁]
  have hxX : x * X = x ^ (-(D : ℝ)) := by
    dsimp only [X, p]
    calc
      x * x ^ (-(D : ℝ) - 1) = x ^ (1 : ℝ) * x ^ (-(D : ℝ) - 1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; ring
  refine ⟨hhalf, ?_, ?_⟩
  · have hcoef : (1 + x * Real.log 2) / Real.log 2 ≤ C * x := by
      calc
        _ = 1 / Real.log 2 + x := by rw [add_div, mul_div_cancel_right₀ _ hl.ne']
        _ ≤ x / Real.log 2 + x := add_le_add (div_le_div_of_nonneg_right hx hl.le) le_rfl
        _ = C * x := by dsimp only [C]; ring
    have he : t + 2 * A ≤ (3 / (64 * C)) * X ^ 2 :=
      (add_le_add ht' (mul_le_mul_of_nonneg_left hA' (by norm_num : (0 : ℝ) ≤ 2))).trans_eq (by ring)
    have hh : (C * x) * ((3 / (64 * C)) * X ^ 2) = (3 / 64) * x * X ^ 2 := by
      field_simp [hC.ne']
    calc
      _ ≤ (C * x) * ((3 / (64 * C)) * X ^ 2) :=
        mul_le_mul hcoef he (by dsimp only [t, A, centerThreshold, centerDiscardBound]; positivity) (by positivity)
      _ = _ := hh
      _ ≤ x * X := by
        have hX' := mul_le_mul_of_nonneg_left hXsq hx₀.le
        nlinarith only [hX', show 0 ≤ x * X by positivity]
      _ = _ := hxX
  · have hsqrt : Real.sqrt (t + A) ≤ X / 4 := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity, hE.trans (by nlinarith [sq_nonneg X])⟩
    have hent := InfoTheory.Solutions.RelayChannelSupport.ChongMotani.binaryEntropy_le_two_sqrt h₀ (hhalf.trans (by norm_num))
    have hsqrt' : Real.sqrt ((t + A) * (1 - (t + A))) ≤ Real.sqrt (t + A) := by
      apply Real.sqrt_le_sqrt
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_le_self 1 h₀) h₀
    have hb := hent.trans (mul_le_mul_of_nonneg_left hsqrt' (by norm_num))

    calc
      _ ≤ 2 * Real.sqrt (t + A) + (t + A) * x := add_le_add hb le_rfl
      _ ≤ x * X := by
        have he' := mul_le_mul_of_nonneg_right (hE.trans (by linarith only [hXsq])) hx₀.le
        have hxx := le_mul_of_one_le_left hX.le hx
        have hh := mul_le_mul_of_nonneg_right hXsq hx₀.le
        nlinarith only [hsqrt, he', hxx, hh, show 0 ≤ x * X by positivity]
      _ = _ := hxX

run_cmd do
  let decl := ``eventually_center_budget
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
