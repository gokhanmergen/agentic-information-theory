import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Dichotomy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The asymptotic statements of Theorems 2 and 3

* Theorem 2(2): with `k = max(2, ⌊√d⌋)` the block family gives
  `I_P - I_Q ≥ 2h(ε) + ε log₂ d - 24 ε / √d` for every `d ≥ 3`, `ε ∈ [0,1]`
  (the paper's `2h(ε) + ε log₂ d - O(ε/√d)`, with an explicit constant).
* Theorem 2(3), second line of eq. (binary-cmi-lower):
  `(1+ε) h(2ε/(1+ε)) - ε = 2ε log₂(1/ε) + (2/ln 2 - 3) ε + O(ε²)` as `ε → 0⁺`.
* Theorem 3, eq. (binary-expansion): at `p = √ε / 2`,
  `2(h(p) - h(p - ε/2)) + p h(ε/p) + ε = h(ε) + ε - ε^{3/2} / ln 2 + O(ε²)` as `ε → 0⁺`.
-/

open scoped BigOperators Topology
open InfoTheory InfoTheory.Bridge Filter Asymptotics

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

section LogRemainders

lemma log_rem1 {u : ℝ} (h : |u| ≤ 1 / 2) : |u + Real.log (1 - u)| ≤ 2 * u ^ 2 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := u) (by linarith) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at h1
  have hpos : 0 < 1 - |u| := by linarith
  refine h1.trans ?_
  rw [div_le_iff₀ hpos, sq_abs]
  nlinarith [sq_nonneg u]

lemma log_rem3 {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    |Real.log (1 - u) + u + u ^ 2 / 2 + u ^ 3 / 3| ≤ 2 * u ^ 4 := by
  have hu : |u| = u := abs_of_nonneg h0
  have h := Real.abs_log_sub_add_sum_range_le (x := u) (by rw [hu]; linarith) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hu] at h
  norm_num at h
  have e : Real.log (1 - u) + u + u ^ 2 / 2 + u ^ 3 / 3 =
      u + u ^ 2 / 2 + u ^ 3 / 3 + Real.log (1 - u) := by ring
  rw [e]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg h0 4]

end LogRemainders

section BlockSqrt

/-- With `k = max(2, ⌊√d⌋)`: `2 ≤ k ≤ d - 1` and
`log₂((k-1)(d-k)/k) ≥ log₂ d - 24/√d` for every `d ≥ 3`. -/
lemma block_sqrt_gap {d : ℕ} (hd : 3 ≤ d) :
    2 ≤ max 2 ⌊Real.sqrt d⌋₊ ∧ max 2 ⌊Real.sqrt d⌋₊ + 1 ≤ d ∧
      log2 d - 24 / Real.sqrt d ≤
        log2 (((max 2 ⌊Real.sqrt d⌋₊ : ℕ) - 1 : ℝ) * ((d - max 2 ⌊Real.sqrt d⌋₊ : ℕ) : ℝ) /
          (max 2 ⌊Real.sqrt d⌋₊ : ℕ)) := by
  obtain ⟨hm1, hmd, hle, hlt, hsq, hsq'⟩ := floor_sqrt_facts (d := d) (by omega)
  set m := ⌊Real.sqrt d⌋₊ with hm
  set k := max 2 m with hk
  have hD : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  have htsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by linarith)
  -- `k ≤ d - 1` and the real facts about `k`
  have hk2 : 2 ≤ k := le_max_left _ _
  have hkd : k + 1 ≤ d := by
    rcases le_total m 2 with h | h
    · rw [hk, max_eq_left h]; omega
    · rw [hk, max_eq_right h]; exact hmd
  have hK2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hKd : (k : ℝ) + 1 ≤ d := by exact_mod_cast hkd
  have hcast : ((d - k : ℕ) : ℝ) = d - k := by rw [Nat.cast_sub (by omega)]
  -- the key estimate `(k² - k + d) √d ≤ 16 (k - 1)(d - k)`
  have hkey : ((k : ℝ) ^ 2 - k + d) * Real.sqrt d ≤ 16 * ((k : ℝ) - 1) * (d - k) := by
    rcases le_total m 2 with h | h
    · -- `k = 2`, `d ≤ 8`
      have hk' : k = 2 := by rw [hk, max_eq_left h]
      rw [hk']
      have hm2 : (m : ℝ) ≤ 2 := by exact_mod_cast h
      have hd8 : (d : ℝ) < 9 := by nlinarith
      have ht3 : Real.sqrt d < 3 := by nlinarith
      push_cast
      nlinarith
    · have hk' : k = m := by rw [hk, max_eq_right h]
      rw [hk']
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast h
      -- `m ≤ d/2`, `√d ≤ 2m`
      have hmd2 : 2 * (m : ℝ) ≤ d := by nlinarith
      have ht2 : Real.sqrt d ≤ 2 * m := by linarith
      have hA : (m : ℝ) ^ 2 - m + d ≤ 2 * d := by nlinarith
      have hB : (m : ℝ) * d ≤ 4 * ((m : ℝ) - 1) * (d - m) := by nlinarith
      calc ((m : ℝ) ^ 2 - m + d) * Real.sqrt d ≤ 2 * d * (2 * m) := by
            apply mul_le_mul hA ht2 ht.le (by positivity)
        _ = 4 * ((m : ℝ) * d) := by ring
        _ ≤ 4 * (4 * ((m : ℝ) - 1) * (d - m)) := by linarith
        _ = 16 * ((m : ℝ) - 1) * (d - m) := by ring
  refine ⟨hk2, hkd, ?_⟩
  rw [hcast]
  have hK1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hDK : (0 : ℝ) < (d : ℝ) - k := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl23 : (2 : ℝ) / 3 ≤ Real.log 2 := by have := Real.log_two_gt_d9; norm_num at this; linarith
  -- `log d - log((k-1)(d-k)/k) = -log r ≤ 1/r - 1`
  set r : ℝ := ((k : ℝ) - 1) * (d - k) / k / d with hr
  have hrpos : 0 < r := by positivity
  have hdpos : (0 : ℝ) < d := by linarith
  have hsplit : log2 (((k : ℝ) - 1) * (d - k) / k) = log2 d + Real.log r / Real.log 2 := by
    unfold log2
    rw [hr, Real.log_div (by positivity) hdpos.ne']
    field_simp
    ring
  have hlog : -Real.log r ≤ 1 / r - 1 := by
    have := Real.one_sub_inv_le_log_of_pos hrpos
    rw [one_div]; linarith
  have hinv : 1 / r - 1 = ((k : ℝ) ^ 2 - k + d) / (((k : ℝ) - 1) * (d - k)) := by
    rw [hr]; field_simp; ring
  have hbound : 1 / r - 1 ≤ 16 / Real.sqrt d := by
    rw [hinv, div_le_div_iff₀ (by positivity) ht]
    linarith
  rw [hsplit]
  have h16 : 16 / Real.sqrt d / Real.log 2 ≤ 24 / Real.sqrt d := by
    rw [div_div, div_le_div_iff₀ (by positivity) ht]
    nlinarith
  have : -Real.log r / Real.log 2 ≤ 16 / Real.sqrt d / Real.log 2 :=
    div_le_div_of_nonneg_right (hlog.trans hbound) hl.le
  have e : -Real.log r / Real.log 2 = -(Real.log r / Real.log 2) := by ring
  linarith

/-- **Theorem 2(2), `k = max(2, ⌊√d⌋)`**: for every `d ≥ 3` and `ε ∈ [0,1]` the block pair on a
`d × d` alphabet has `TV = ε` and `I_P - I_Q ≥ 2h(ε) + ε log₂ d - 24 ε / √d`. -/
theorem block_sqrt_lower {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∃ P Q : ProbDist ((Fin (max 2 ⌊Real.sqrt d⌋₊) ⊕ Fin (d - max 2 ⌊Real.sqrt d⌋₊)) ×
        (Fin (max 2 ⌊Real.sqrt d⌋₊) ⊕ Fin (d - max 2 ⌊Real.sqrt d⌋₊))),
      Fintype.card (Fin (max 2 ⌊Real.sqrt d⌋₊) ⊕ Fin (d - max 2 ⌊Real.sqrt d⌋₊)) = d ∧
      tvDistance P Q = ε ∧
      2 * binaryEntropy ε + ε * log2 d - 24 * ε / Real.sqrt d ≤ mutualInfo P - mutualInfo Q := by
  obtain ⟨hk2, hkd, hgap⟩ := block_sqrt_gap hd
  have hm : 1 ≤ d - max 2 ⌊Real.sqrt d⌋₊ := by omega
  obtain ⟨htv, hval⟩ := block_lower hk2 hm h0 h1
  refine ⟨_, _, by simp only [Fintype.card_sum, Fintype.card_fin]; omega, htv, ?_⟩
  rw [hval]
  have := mul_le_mul_of_nonneg_left hgap h0
  have e : ε * (log2 d - 24 / Real.sqrt d) = ε * log2 d - 24 * ε / Real.sqrt d := by ring
  linarith

end BlockSqrt

section BinaryCmi

/-- The exact error term of the binary CMI expansion. -/
lemma binaryCmi_error {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ((1 + ε) * binaryEntropy (2 * ε / (1 + ε)) - ε) -
        (2 * ε * log2 (1 / ε) + (2 / Real.log 2 - 3) * ε) =
      ((1 + ε) * (Real.log (1 + ε) - ε) - (1 - ε) * (Real.log (1 - ε) + ε)) / Real.log 2 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hu0 : 0 ≤ 2 * ε / (1 + ε) := by positivity
  have hu1 : 0 ≤ 1 - 2 * ε / (1 + ε) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  unfold binaryEntropy
  rw [nplp_eq_log hu0, nplp_eq_log hu1]
  have e1 : 1 - 2 * ε / (1 + ε) = (1 - ε) / (1 + ε) := by field_simp; ring
  rw [e1, Real.log_div (by positivity) (by linarith), Real.log_div (by linarith) (by linarith),
    Real.log_mul (by norm_num) h0.ne']
  unfold log2
  rw [one_div, Real.log_inv]
  field_simp
  ring

/-- **Theorem 2(3), second line of eq. (binary-cmi-lower)**:
`(1+ε) h(2ε/(1+ε)) - ε = 2ε log₂(1/ε) + (2/ln 2 - 3) ε + O(ε²)` as `ε → 0⁺`. -/
theorem binaryCmi_expansion :
    (fun ε : ℝ => ((1 + ε) * binaryEntropy (2 * ε / (1 + ε)) - ε) -
      (2 * ε * log2 (1 / ε) + (2 / Real.log 2 - 3) * ε)) =O[𝓝[>] 0] (fun ε => ε ^ 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine IsBigO.of_bound (5 / Real.log 2) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε ⟨h0, h1⟩
  rw [binaryCmi_error h0 (by linarith), Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos hl, abs_of_nonneg (sq_nonneg ε), div_le_iff₀ hl]
  have ha := log_rem1 (u := -ε) (by rw [abs_neg, abs_of_pos h0]; linarith)
  have hb := log_rem1 (u := ε) (by rw [abs_of_pos h0]; linarith)
  rw [sub_neg_eq_add, neg_sq] at ha
  have ha' : |Real.log (1 + ε) - ε| ≤ 2 * ε ^ 2 := by
    rw [show Real.log (1 + ε) - ε = -ε + Real.log (1 + ε) by ring]; exact ha
  have hb' : |Real.log (1 - ε) + ε| ≤ 2 * ε ^ 2 := by rw [add_comm]; exact hb
  have e : 5 / Real.log 2 * ε ^ 2 * Real.log 2 = 5 * ε ^ 2 := by field_simp
  rw [e]
  calc |(1 + ε) * (Real.log (1 + ε) - ε) - (1 - ε) * (Real.log (1 - ε) + ε)|
      ≤ |(1 + ε) * (Real.log (1 + ε) - ε)| + |(1 - ε) * (Real.log (1 - ε) + ε)| := abs_sub _ _
    _ = (1 + ε) * |Real.log (1 + ε) - ε| + (1 - ε) * |Real.log (1 - ε) + ε| := by
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + ε),
          abs_of_pos (by linarith : (0 : ℝ) < 1 - ε)]
    _ ≤ (1 + ε) * (2 * ε ^ 2) + (1 - ε) * (2 * ε ^ 2) := by
        gcongr
        linarith
    _ ≤ 5 * ε ^ 2 := by nlinarith [sq_nonneg ε]

end BinaryCmi

section BinaryFamily

/-- The polynomial-plus-remainder form of the binary-family error (in nats, `s = √ε`). -/
lemma binaryFamily_error {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) :
    (2 * (binaryEntropy (s / 2) - binaryEntropy (s / 2 - s ^ 2 / 2)) +
        (s / 2) * binaryEntropy (s ^ 2 / (s / 2)) + s ^ 2) -
      (binaryEntropy (s ^ 2) + s ^ 2 - s ^ 2 * s / Real.log 2) =
    (s ^ 4 * (9 * s ^ 4 - 4 * s ^ 3 + 9 * s ^ 2 - 57 * s + 3) / 24 +
      s * (1 - s) * (Real.log (1 - s) + s + s ^ 2 / 2 + s ^ 3 / 3) +
      (s - 2) * (Real.log (1 - s / 2) + s / 2 + (s / 2) ^ 2 / 2 + (s / 2) ^ 3 / 3) +
      (s ^ 2 - s + 2) * (Real.log (1 - (s / 2 - s ^ 2 / 2)) + (s / 2 - s ^ 2 / 2) +
        (s / 2 - s ^ 2 / 2) ^ 2 / 2 + (s / 2 - s ^ 2 / 2) ^ 3 / 3) +
      s * (2 * s - 1) / 2 * (Real.log (1 - 2 * s) + 2 * s + (2 * s) ^ 2 / 2 + (2 * s) ^ 3 / 3) +
      (1 - s ^ 2) * (Real.log (1 - s ^ 2) + s ^ 2 + (s ^ 2) ^ 2 / 2 + (s ^ 2) ^ 3 / 3)) /
      Real.log 2 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e2s : s ^ 2 / (s / 2) = 2 * s := by field_simp
  rw [e2s]
  unfold binaryEntropy
  have hu : s / 2 - s ^ 2 / 2 = s * (1 - s) / 2 := by ring
  rw [nplp_eq_log (by positivity : (0 : ℝ) ≤ s / 2),
    nplp_eq_log (by linarith : (0 : ℝ) ≤ 1 - s / 2),
    nplp_eq_log (by nlinarith : (0 : ℝ) ≤ s / 2 - s ^ 2 / 2),
    nplp_eq_log (by nlinarith : (0 : ℝ) ≤ 1 - (s / 2 - s ^ 2 / 2)),
    nplp_eq_log (by positivity : (0 : ℝ) ≤ 2 * s),
    nplp_eq_log (by linarith : (0 : ℝ) ≤ 1 - 2 * s),
    nplp_eq_log (by positivity : (0 : ℝ) ≤ s ^ 2),
    nplp_eq_log (by nlinarith : (0 : ℝ) ≤ 1 - s ^ 2)]
  have l1 : Real.log (s / 2) = Real.log s - Real.log 2 := Real.log_div h0.ne' (by norm_num)
  have l2 : Real.log (s / 2 - s ^ 2 / 2) = Real.log s + Real.log (1 - s) - Real.log 2 := by
    rw [hu, Real.log_div (by nlinarith) (by norm_num), Real.log_mul h0.ne' (by linarith)]
  have l3 : Real.log (2 * s) = Real.log 2 + Real.log s := Real.log_mul (by norm_num) h0.ne'
  have l4 : Real.log (s ^ 2) = 2 * Real.log s := by
    rw [Real.log_pow]; push_cast; ring
  rw [l1, l2, l3, l4]
  field_simp
  ring

lemma abs_add_six (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  calc |a + b + c + d + e + f| ≤ |a + b + c + d + e| + |f| := abs_add_le _ _
    _ ≤ |a + b + c + d| + |e| + |f| := by gcongr; exact abs_add_le _ _
    _ ≤ |a + b + c| + |d| + |e| + |f| := by gcongr; exact abs_add_le _ _
    _ ≤ |a + b| + |c| + |d| + |e| + |f| := by gcongr; exact abs_add_le _ _
    _ ≤ |a| + |b| + |c| + |d| + |e| + |f| := by gcongr; exact abs_add_le _ _

/-- The remainder estimate behind eq. (binary-expansion). -/
lemma poly_bound {s R1 R2 R3 R4 R5 : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4)
    (r1 : |R1| ≤ 2 * s ^ 4) (r2 : |R2| ≤ 2 * (s / 2) ^ 4)
    (r3 : |R3| ≤ 2 * (s / 2 - s ^ 2 / 2) ^ 4) (r4 : |R4| ≤ 2 * (2 * s) ^ 4)
    (r5 : |R5| ≤ 2 * (s ^ 2) ^ 4) :
    |s ^ 4 * (9 * s ^ 4 - 4 * s ^ 3 + 9 * s ^ 2 - 57 * s + 3) / 24 + s * (1 - s) * R1 +
      (s - 2) * R2 + (s ^ 2 - s + 2) * R3 + s * (2 * s - 1) / 2 * R4 + (1 - s ^ 2) * R5| ≤
      13 * s ^ 4 := by
  have h4 : 0 ≤ s ^ 4 := by positivity
  have hs4 : s ^ 4 ≤ 1 / 256 := by
    have := pow_le_pow_left₀ h0.le h1.le 4
    norm_num at this; linarith
  have hu0 : 0 ≤ s / 2 - s ^ 2 / 2 := by nlinarith
  have hu1 : s / 2 - s ^ 2 / 2 ≤ s / 2 := by nlinarith
  have hpoly : |s ^ 4 * (9 * s ^ 4 - 4 * s ^ 3 + 9 * s ^ 2 - 57 * s + 3) / 24| ≤ 4 * s ^ 4 := by
    have hq : |9 * s ^ 4 - 4 * s ^ 3 + 9 * s ^ 2 - 57 * s + 3| ≤ 96 := by
      rw [abs_le]
      have : s ^ 2 ≤ 1 := by nlinarith
      have : s ^ 3 ≤ 1 := by nlinarith
      have : s ^ 4 ≤ 1 := by nlinarith
      constructor <;> nlinarith [pow_pos h0 2, pow_pos h0 3]
    rw [abs_div, abs_mul, abs_of_nonneg h4, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have ht1 : |s * (1 - s) * R1| ≤ 2 * s ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ s * (1 - s))]
    have hc : s * (1 - s) ≤ 1 := by nlinarith
    calc s * (1 - s) * |R1| ≤ 1 * |R1| := by gcongr
      _ ≤ 2 * s ^ 4 := by linarith
  have ht2 : |(s - 2) * R2| ≤ s ^ 4 := by
    rw [abs_mul, abs_of_neg (by linarith : s - 2 < 0)]
    have e : (s / 2) ^ 4 = s ^ 4 / 16 := by ring
    rw [e] at r2
    have hc : -(s - 2) ≤ 2 := by linarith
    calc -(s - 2) * |R2| ≤ 2 * |R2| := by gcongr
      _ ≤ s ^ 4 := by linarith
  have ht3 : |(s ^ 2 - s + 2) * R3| ≤ s ^ 4 := by
    rw [abs_mul, abs_of_pos (by nlinarith : 0 < s ^ 2 - s + 2)]
    have hpow : (s / 2 - s ^ 2 / 2) ^ 4 ≤ (s / 2) ^ 4 := pow_le_pow_left₀ hu0 hu1 4
    have e : (s / 2) ^ 4 = s ^ 4 / 16 := by ring
    have hc : s ^ 2 - s + 2 ≤ 2 := by nlinarith
    calc (s ^ 2 - s + 2) * |R3| ≤ 2 * |R3| := by gcongr
      _ ≤ s ^ 4 := by linarith
  have ht4 : |s * (2 * s - 1) / 2 * R4| ≤ 4 * s ^ 4 := by
    rw [abs_mul, abs_of_nonpos (by nlinarith : s * (2 * s - 1) / 2 ≤ 0)]
    have e : (2 * s) ^ 4 = 16 * s ^ 4 := by ring
    rw [e] at r4
    have hc : -(s * (2 * s - 1) / 2) ≤ 1 / 8 := by nlinarith
    calc -(s * (2 * s - 1) / 2) * |R4| ≤ 1 / 8 * |R4| := by gcongr
      _ ≤ 4 * s ^ 4 := by linarith
  have ht5 : |(1 - s ^ 2) * R5| ≤ s ^ 4 := by
    rw [abs_mul, abs_of_pos (by nlinarith : 0 < 1 - s ^ 2)]
    have e : (s ^ 2) ^ 4 = s ^ 4 * s ^ 4 := by ring
    rw [e] at r5
    have hc : 1 - s ^ 2 ≤ 1 := by nlinarith
    have h8 : s ^ 4 * s ^ 4 ≤ s ^ 4 / 256 := by nlinarith
    calc (1 - s ^ 2) * |R5| ≤ 1 * |R5| := by gcongr
      _ ≤ s ^ 4 := by linarith
  have tri := abs_add_six (s ^ 4 * (9 * s ^ 4 - 4 * s ^ 3 + 9 * s ^ 2 - 57 * s + 3) / 24)
    (s * (1 - s) * R1) ((s - 2) * R2) ((s ^ 2 - s + 2) * R3) (s * (2 * s - 1) / 2 * R4)
    ((1 - s ^ 2) * R5)
  linarith

/-- **Theorem 3, eq. (binary-expansion)**: at `p = √ε / 2`,
`2(h(p) - h(p - ε/2)) + p h(ε/p) + ε = h(ε) + ε - ε^{3/2}/ln 2 + O(ε²)` as `ε → 0⁺`
(`ε^{3/2}` written `ε √ε`). -/
theorem binaryFamily_expansion :
    (fun ε : ℝ => (2 * (binaryEntropy (Real.sqrt ε / 2) - binaryEntropy (Real.sqrt ε / 2 - ε / 2)) +
        (Real.sqrt ε / 2) * binaryEntropy (ε / (Real.sqrt ε / 2)) + ε) -
      (binaryEntropy ε + ε - ε * Real.sqrt ε / Real.log 2)) =O[𝓝[>] 0] (fun ε => ε ^ 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine IsBigO.of_bound (13 / Real.log 2) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num)] with ε ⟨h0, h1⟩
  set s := Real.sqrt ε with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr h0
  have hsε : s ^ 2 = ε := Real.sq_sqrt h0.le
  have hs1 : s < 1 / 4 := by
    rw [show (1 : ℝ) / 4 = Real.sqrt (1 / 16) by
      rw [show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt h0.le h1
  rw [← hsε]
  rw [binaryFamily_error hs0 hs1, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hl,
    abs_of_nonneg (sq_nonneg (s ^ 2)), div_le_iff₀ hl]
  have e : 13 / Real.log 2 * (s ^ 2) ^ 2 * Real.log 2 = 13 * s ^ 4 := by field_simp
  rw [e]
  have hu0 : 0 ≤ s / 2 - s ^ 2 / 2 := by nlinarith
  exact poly_bound hs0 hs1 (log_rem3 (u := s) hs0.le (by linarith))
    (log_rem3 (u := s / 2) (by positivity) (by linarith))
    (log_rem3 (u := s / 2 - s ^ 2 / 2) hu0 (by nlinarith))
    (log_rem3 (u := 2 * s) (by positivity) (by linarith))
    (log_rem3 (u := s ^ 2) (by positivity) (by nlinarith))

end BinaryFamily

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
