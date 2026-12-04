module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedConverse

@[expose] public section

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

/-- A good stopped-prefix likelihood test yields the clipped continuation
error exponent in the macroscopic converse. Here `t` is the normalized
initial dwell and `s` is the realized stopped log-likelihood ratio. -/
theorem continuation_error_exponent {b β s t d g L δ ζ η : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hζ : 0 ≤ ζ) (hb : b ≤ 1)
    (hβ : β ≤ Real.exp (-g*L+ζ))
    (hweight : Real.exp (-s)*b ≤ β/η)
    (hprefix : s ≤ t*d*L+δ*L) :
    b ≤ Real.exp (-max (g-t*d-δ) 0*L+ζ+Real.log (1/η)) := by
  by_cases h : 0 ≤ g-t*d-δ
  · rw [max_eq_left h]
    have hcancel : Real.exp (-s)*b*Real.exp s = b := by
      calc
        _ = b*(Real.exp (-s)*Real.exp s) := by ring
        _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hscale : b ≤ β/η*Real.exp s := by
      have hmul := mul_le_mul_of_nonneg_right hweight (Real.exp_pos s).le
      rwa [hcancel] at hmul
    have hrecip : 0 < 1/η := div_pos zero_lt_one hη
    calc
      _ ≤ β/η*Real.exp s := hscale
      _ ≤ Real.exp (-g*L+ζ)/η*Real.exp s :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hβ hη.le) (Real.exp_pos _).le
      _ = Real.exp (-g*L+ζ+Real.log (1/η)+s) := by
        rw [Real.exp_add (-g*L+ζ+Real.log (1/η)) s,
          Real.exp_add (-g*L+ζ) (Real.log (1/η)), Real.exp_log hrecip]
        simp only [div_eq_mul_inv, one_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hprefix])
  · rw [max_eq_right (le_of_lt (lt_of_not_ge h)), neg_zero, zero_mul, zero_add]
    apply hb.trans
    apply Real.one_le_exp_iff.mpr
    refine add_nonneg hζ (Real.log_nonneg ?_)
    exact (le_div_iff₀ hη).mpr (by simpa using hη₁)

/-- The normalized initial dwell requirement on the stopping branch.
`T` is the restricted dwell expectation, and `e` bounds the absolute
centered log-likelihood contribution from the smaller decision event. -/
theorem terminal_branch_normalized_requirement {p p₀ ε η g L ζ T d e : ℝ}
    (hη : 0 < η) (hη₀ : η ≤ p₀) (hp₀₁ : p₀ ≤ 1)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ η/2) (hpLower : p₀-ε ≤ p) (hpUpper : p ≤ p₀)
    (hg₀ : 0 ≤ g) (hg₁ : g ≤ 1) (hL : 0 < L) (hζ : 0 ≤ ζ)
    (hTerm : p*g*L-p*(ζ+Real.log (1/p)) ≤ T*d+e) :
    g-ε/p₀-(ζ+Real.log (2/η))/L-e/(p₀*L) ≤ (T/(p₀*L))*d := by
  have hp₀ : 0 < p₀ := hη.trans_le hη₀
  have hp : 0 < p := by linarith
  have hp₁ : p ≤ 1 := hpUpper.trans hp₀₁
  have hlog₀ : 0 ≤ Real.log (1/p) := Real.log_nonneg ((le_div_iff₀ hp).mpr (by simpa using hp₁))
  have hlog : Real.log (1/p) ≤ Real.log (2/η) :=
    Real.log_le_log (div_pos zero_lt_one hp) ((div_le_div_iff₀ hp hη).mpr (by linarith))
  have hpenalty : p*(ζ+Real.log (1/p)) ≤ p₀*(ζ+Real.log (2/η)) := by
    calc
      _ ≤ p₀*(ζ+Real.log (1/p)) := mul_le_mul_of_nonneg_right hpUpper (add_nonneg hζ hlog₀)
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hlog _) hp₀.le
  have hlinear : (p₀-ε)*g*L ≤ p*g*L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpLower hg₀) hL.le
  have herror : ε*g*L ≤ ε*L := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg₁ hε₀) hL.le
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos hp₀ hL)).mpr
  have hnorm : (g-ε/p₀-(ζ+Real.log (2/η))/L-e/(p₀*L))*(p₀*L) =
      p₀*g*L-ε*L-p₀*(ζ+Real.log (2/η))-e := by
    field_simp [hp₀.ne',hL.ne']
  rw [hnorm]
  nlinarith only [hTerm,hlinear,hpenalty,herror]

/-- Capping the total cost after one switch is bounded by paying that
switch and capping the continuation at one fewer unit of depth. -/
theorem capped_continuation_cost_le {c J r costFloor : ℝ} (hc : costFloor ≤ c) :
    min (c+J) (r*costFloor) ≤ c + min J ((r-1)*costFloor) := by
  rw [add_min]
  exact min_le_min le_rfl (by linarith)

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
