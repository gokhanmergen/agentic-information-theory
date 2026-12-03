import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventHit

/-! Scaled flag entropies for the binomial decoding radius. -/

open InfoTheory InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

/-- Binary entropy is at most x times the base-two logarithm of e/x,
with its continuous value at zero. -/
theorem binaryEntropy_le_rare_event_log {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    binaryEntropy x ≤ x * ((Real.log 2)⁻¹ - log2 x) := by
  rw [binaryEntropy_eq_binEntropy_div hx hx', div_le_iff₀ (Real.log_pos one_lt_two),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have h := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hx')
  have he : x * ((Real.log 2)⁻¹ - log2 x) * Real.log 2 = Real.negMulLog x + x := by
    unfold log2 Real.negMulLog
    field_simp [(Real.log_pos one_lt_two).ne']
    ring
  rw [he]
  linarith only [h]

/-- The exact type probability bounds the base-two reciprocal log of the hit
event. -/
theorem bscHitMass_neg_log2_le {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n w : ℕ} (hw : 0 < w) (hw' : w < n) :
    -log2 (bscHitMass p n w) ≤ log2 ((n:ℝ)+1) + (n:ℝ)*binaryRelativeEntropy ((w:ℝ)/n) p := by
  let d := binaryRelativeEntropy ((w:ℝ)/n) p
  have h := (bernoulliWeight_type_lower hp hp' hw hw').trans
    (bernoulliWeight_le_bscHitMass hp.le hp'.le (show w ≤ w by rfl))
  change (1:ℝ)/((n:ℝ)+1) * (2:ℝ)^(-(n:ℝ)*d) ≤ bscHitMass p n w at h
  have h₂ : (0:ℝ) < 2 := by norm_num
  have hlog : log2 ((1:ℝ)/((n:ℝ)+1) * (2:ℝ)^(-(n:ℝ)*d)) ≤ log2 (bscHitMass p n w) :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity) h) (Real.log_pos one_lt_two).le
  rw [log2_mul_pos (by positivity) (Real.rpow_pos_of_pos h₂ _),
    log2_div_pos zero_lt_one (by positivity)] at hlog
  have hpow : log2 ((2:ℝ)^(-(n:ℝ)*d)) = -(n:ℝ)*d := by
    unfold log2
    rw [Real.log_rpow h₂, mul_div_assoc, div_self (Real.log_pos one_lt_two).ne', mul_one]
  have h₁ : log2 1 = 0 := by simp [log2]
  rw [hpow, h₁] at hlog
  linarith only [hlog]

/-- Uniform finite upper bound on the flag-entropy penalty after normalizing by
blocklength and hit probability. Taking `β = 1` gives the true-hit penalty. -/
theorem bscHitMass_scaled_binaryEntropy_le {p β : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n w : ℕ} (hw : 0 < w) (hw' : w < n) (hβ : 0 < β) (hβ' : β ≤ 1) :
    let a := bscHitMass p n w
    binaryEntropy (β*a) / ((n:ℝ)*a) ≤ β * (binaryRelativeEntropy ((w:ℝ)/n) p +
      ((Real.log 2)⁻¹ - log2 β + log2 ((n:ℝ)+1)) / (n:ℝ)) := by
  dsimp only
  let a := bscHitMass p n w
  let d := binaryRelativeEntropy ((w:ℝ)/n) p
  have ha : 0 < a := bscHitMass_pos hp hp' n w
  have ha' : a ≤ 1 := bscHitMass_le_one hp.le hp'.le hw'.le
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hw.trans hw')
  have h := binaryEntropy_le_rare_event_log (mul_nonneg hβ.le ha.le)
    ((mul_le_mul_of_nonneg_right hβ' ha.le).trans (by simpa using ha'))
  have hlog := bscHitMass_neg_log2_le hp hp' hw hw'
  rw [log2_mul_pos hβ ha] at h
  change -log2 a ≤ _ at hlog
  apply (div_le_iff₀ (mul_pos hn ha)).mpr
  calc
    _ ≤ β*a*((Real.log 2)⁻¹ - (log2 β + log2 a)) := h
    _ ≤ β*a*((n:ℝ)*d + ((Real.log 2)⁻¹ - log2 β + log2 ((n:ℝ)+1))) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hβ.le ha.le)
      linarith only [hlog]
    _ = _ := by
      field_simp [hn.ne']
      ring

end InfoTheory.PaperProofs.PrimitiveBscRelay
