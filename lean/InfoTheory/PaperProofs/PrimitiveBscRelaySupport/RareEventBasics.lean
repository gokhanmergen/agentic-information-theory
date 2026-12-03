import InfoTheory.Known.Coding

/-! Weight comparison in the rare-event decoder's false-alarm bound. -/

open scoped BigOperators
open InfoTheory InfoTheory.Known

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

/-- Hamming-weight probability under independent Bernoulli noise. -/
noncomputable def bernoulliWeight (p : ℝ) (n i : ℕ) : ℝ :=
  (n.choose i : ℝ) * p^i * (1-p)^(n-i)

/-- The arithmetic in the false-alarm bound of Theorem 2. The first factor on
the left multiplies the exact binary Hamming-ball size. The mass on the right
is the binomial lower tail at the same radius. -/
theorem false_alarm_weight_comparison {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1/2)
    {n K w M : ℕ} (hw : w ≤ n)
    (hM : (M:ℝ) ≤ (2:ℝ)^((n:ℝ)*(1-binaryEntropy p+δ)))
    (hthreshold : (w:ℝ)+K ≤ n*(p - δ/log2 ((1-p)/p))) :
    ((M:ℝ)/(2:ℝ)^n) * (∑ i ∈ Finset.range (w+1), (n.choose i:ℝ)) ≤
      (2:ℝ)^(-(log2 ((1-p)/p))*(K:ℝ)) *
        ∑ i ∈ Finset.range (w+1), bernoulliWeight p n i := by
  let c := log2 ((1-p)/p)
  let A := 1-binaryEntropy p+δ
  have hq : 0 < 1-p := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < c :=
    div_pos (Real.log_pos ((lt_div_iff₀ hp0).mpr (by linarith))) hlog
  have he : c * Real.log 2 = Real.log (1-p) - Real.log p := by
    dsimp [c, log2]
    rw [div_mul_cancel₀ _ hlog.ne', Real.log_div hq.ne' hp0.ne']
  have hh := binaryEntropy_mul_log_two hp0 (show p < 1 by linarith)
  have hratio : (M:ℝ)/(2:ℝ)^n ≤ (2:ℝ)^((n:ℝ)*(A-1)) := by
    calc
      _ ≤ (2:ℝ)^((n:ℝ)*A)/(2:ℝ)^n :=
        div_le_div_of_nonneg_right hM (by positivity)
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num)]; congr 1; ring
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hiw : i ≤ w := Finset.mem_range_succ_iff.mp hi
  have hin : i ≤ n := hiw.trans hw
  have hi' : (i:ℝ) ≤ w := by exact_mod_cast hiw
  have hithreshold : (i:ℝ)+K ≤ (n:ℝ)*(p-δ/c) := by
    linarith only [hi', hthreshold]
  have hscaled := mul_le_mul_of_nonneg_right hithreshold hc.le
  have hcancel : (δ/c)*c = δ := div_mul_cancel₀ _ hc.ne'
  have hmargin : (n:ℝ)*δ - ((n:ℝ)*p-i)*c ≤ -c*(K:ℝ) := by
    rw [mul_assoc, sub_mul, hcancel] at hscaled
    nlinarith only [hscaled]
  have hmargin' := mul_le_mul_of_nonneg_right hmargin hlog.le
  have hterm : (2:ℝ)^((n:ℝ)*(A-1)) ≤
      (2:ℝ)^(-c*(K:ℝ)) * (p^i * (1-p)^(n-i)) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Nat.cast_sub hin]
    dsimp only [A]
    linear_combination hmargin' - (n:ℝ) * hh + ((n:ℝ)*p-i) * he
  change ((M:ℝ)/(2:ℝ)^n)*(n.choose i:ℝ) ≤
    (2:ℝ)^(-c*(K:ℝ)) * bernoulliWeight p n i
  calc
    _ ≤ ((2:ℝ)^((n:ℝ)*(A-1)))*(n.choose i:ℝ) :=
      mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
    _ ≤ ((2:ℝ)^(-c*(K:ℝ)) * (p^i * (1-p)^(n-i))) * (n.choose i:ℝ) :=
      mul_le_mul_of_nonneg_right hterm (Nat.cast_nonneg _)
    _ = _ := by unfold bernoulliWeight; ring


/-- The parameter range of Theorem 2 places the proposed codebook rate below
one bit per channel use. Consequently its message alphabet and one erasure
symbol fit the cardinality bound of the super-letter CF input. -/
theorem slope_codebook_rate_lt_one {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1/2)
    (hδ : δ < p*(1-p)*(1-2*p)*log2 ((1-p)/p)/(p^2+(1-p)^2)) :
    1-binaryEntropy p+δ < 1 := by
  let c := log2 ((1-p)/p)
  let w := p^2+(1-p)^2
  have hq : 0 < 1-p := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < c :=
    div_pos (Real.log_pos ((lt_div_iff₀ hp0).mpr (by linarith))) hlog
  have hw : 0 < w := add_pos_of_pos_of_nonneg (sq_pos_of_pos hp0) (sq_nonneg _)
  have hpc : δ < p*c := by
    apply hδ.trans
    apply (div_lt_iff₀ hw).mpr
    have hpos := mul_pos (sq_pos_of_pos hp0) hc
    dsimp only [w]
    nlinarith only [hpos]
  have hc1 : c * Real.log 2 = Real.log (1-p)-Real.log p := by
    dsimp only [c, log2]
    rw [div_mul_cancel₀ _ hlog.ne', Real.log_div hq.ne' hp0.ne']
  have hh := binaryEntropy_mul_log_two hp0 (show p < 1 by linarith)
  have hqlog := Real.log_neg hq (show 1-p < 1 by linarith)
  have hgap : (binaryEntropy p-p*c)*Real.log 2 = -Real.log (1-p) := by
    linear_combination hh - p*hc1
  have hpos : 0 < (binaryEntropy p-p*c)*Real.log 2 := by linarith only [hgap, hqlog]
  linarith only [hpc, pos_of_mul_pos_left hpos hlog.le]

end InfoTheory.PaperProofs.PrimitiveBscRelay
