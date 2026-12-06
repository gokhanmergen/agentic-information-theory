import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.EventRedundancy

/-! Converting a positive-probability renewal gap event to a logarithmic lower bound. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators ENNReal

/-- A gap event with a linear number of hits and a linear interval of forced ages
has a redundancy penalty of order `length * log₂ length`. -/
theorem ctw_redundancy_ge_length_log {n s length m h : ℕ}
    (P : PMF (Word n)) {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hsh : s ≤ h) (hh : h < length) (hL : 4 ≤ length)
    (hhalf : (length : ℝ) / 2 ≤ (length - h : ℕ))
    (hwidth : (length : ℝ) / 4 ≤ (h - s : ℕ))
    (hm : a * length ≤ (m : ℝ)) (hlarge : 1 ≤ a ^ 2 * length)
    (hmass : p ≤ ∑ w : Word n with gapEvent s length m (List.ofFn w), (P w).toReal)
    (hno : ∃ w : Word n, ¬ gapEvent s length m (List.ofFn w)) :
    p * (min (a / 2) (1 / 16) * ((length : ℝ) * log2 length)) - 1 ≤
      klDivergence (finiteLaw P) (finiteLaw (ctwBlock n)) := by
  classical
  have hL' : (4 : ℝ) ≤ length := by exact_mod_cast hL
  have hLpos : 0 < (length : ℝ) := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogL : 0 ≤ log2 (length : ℝ) := by
    exact div_nonneg (Real.log_nonneg (by linarith)) hlog.le
  have hlog_square {x : ℝ} (hx : 0 < x) (h : (length : ℝ) ≤ x ^ 2) :
      log2 (length : ℝ) / 2 ≤ log2 x := by
    have hl := Real.log_le_log hLpos h
    rw [Real.log_pow] at hl
    norm_num at hl
    unfold log2
    apply (le_div_iff₀ hlog).2
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hlog.ne']
    linarith
  have hleft : log2 (length : ℝ) / 2 ≤ log2 ((length - h : ℕ) : ℝ) := by
    have hx : 0 < ((length - h : ℕ) : ℝ) := by linarith
    apply hlog_square hx
    have hsq : ((length : ℝ) / 2) ^ 2 ≤ ((length - h : ℕ) : ℝ) ^ 2 := by
      gcongr
    nlinarith
  have hright : log2 (length : ℝ) / 2 ≤ log2 ((m : ℝ) + 1) := by
    apply hlog_square (by positivity)
    have hsq : (a * (length : ℝ)) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by
      gcongr
      linarith
    have hmul := mul_le_mul_of_nonneg_right hlarge hLpos.le
    nlinarith
  have hmin : min (a / 2) (1 / 16) * ((length : ℝ) * log2 length) ≤
      min ((m : ℝ) * log2 ((length - h : ℕ) : ℝ))
        (((h - s : ℕ) : ℝ) / 2 * log2 ((m : ℝ) + 1)) := by
    apply le_min
    · calc
        _ ≤ (a / 2) * ((length : ℝ) * log2 length) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = (a * length) * (log2 (length : ℝ) / 2) := by ring
        _ ≤ _ := mul_le_mul hm hleft (by positivity) (Nat.cast_nonneg _)
    · calc
        _ ≤ (1 / 16) * ((length : ℝ) * log2 length) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ((length : ℝ) / 4 / 2) * (log2 (length : ℝ) / 2) := by ring
        _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right hwidth (by norm_num)) hright
          (by positivity) (by positivity)
  have hyes : ∃ w : Word n, gapEvent s length m (List.ofFn w) := by
    by_contra! hf
    have : (∑ w : Word n with gapEvent s length m (List.ofFn w), (P w).toReal) = 0 := by
      simp [hf]
    linarith
  have hbase := ctw_redundancy_gap_count P hsh hh hyes hno
  exact (sub_le_sub_right
    (mul_le_mul hmass hmin
      (mul_nonneg (le_min (by positivity) (by norm_num)) (by positivity))
      (hp.le.trans hmass)) 1).trans hbase

end InfoTheory.PaperProofs.RenewalCtwRedundancy
