import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Real-analysis lemmas behind the scheme-K box bound

These are the only transcendental facts the HLL40 box checker relies on:

* `negMulLog_le_tangent`: `-t log t ≤ m - (1 + log m) t` for every `m > 0`, `t ≥ 0`;
* `log_le_of_le`: `log t ≤ log s + (t/s - 1)` for `0 < s`, `0 < t`;
* `mul_log_le_chord`: the chord of the convex `t log t`, with over-estimated endpoint values and
  an over-estimated slope, dominates `t log t` on the interval;
* `log_one_add_mem`: the atanh-series enclosure of `log (1 + x)` used for the log table.
-/

namespace InfoTheory.HLL40

open Real

/-- Tangent bound for `-t log t`, valid for every `m > 0` and `t ≥ 0` (also at `t = 0`). -/
theorem negMulLog_le_tangent {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    negMulLog t ≤ m - (1 + log m) * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [negMulLog]; linarith
  · have h := log_le_sub_one_of_pos (div_pos hm ht)
    rw [log_div hm.ne' ht.ne'] at h
    have h2 : t * (log m - log t) ≤ t * (m / t - 1) := mul_le_mul_of_nonneg_left h ht.le
    have h3 : t * (m / t - 1) = m - t := by field_simp
    rw [h3] at h2
    simp only [negMulLog]
    nlinarith

/-- `log t ≤ log s + (t / s - 1)`. -/
theorem log_le_of_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : log t ≤ log s + (t / s - 1) := by
  have h := log_le_sub_one_of_pos (div_pos ht hs)
  rw [log_div ht.ne' hs.ne'] at h
  linarith

/-- The chord of `t log t` over `[s₁, s₂]`, with endpoint values `A ≥ s₁ log s₁`, `B ≥ s₂ log s₂`
    and any slope `σ ≥ (B - A)/(s₂ - s₁)`, dominates `t log t` on `[s₁, s₂]`. -/
theorem mul_log_le_chord {s1 s2 t A B σ : ℝ} (h0 : 0 ≤ s1) (h1 : s1 ≤ t) (h2 : t ≤ s2)
    (hlt : s1 < s2) (hA : s1 * log s1 ≤ A) (hB : s2 * log s2 ≤ B)
    (hσ : (B - A) / (s2 - s1) ≤ σ) : t * log t ≤ A + σ * (t - s1) := by
  have hd : 0 < s2 - s1 := sub_pos.mpr hlt
  set a := (s2 - t) / (s2 - s1) with ha_def
  set b := (t - s1) / (s2 - s1) with hb_def
  have ha : 0 ≤ a := div_nonneg (by linarith) hd.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hd.le
  have hab : a + b = 1 := by rw [ha_def, hb_def]; field_simp; ring
  have ht : a * s1 + b * s2 = t := by rw [ha_def, hb_def]; field_simp; ring
  have hc := convexOn_mul_log.2 (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (h0.trans hlt.le)) ha hb hab
  simp only [smul_eq_mul] at hc
  rw [ht] at hc
  have h4 : a * (s1 * log s1) + b * (s2 * log s2) ≤ a * A + b * B := by
    have := mul_le_mul_of_nonneg_left hA ha
    have := mul_le_mul_of_nonneg_left hB hb
    linarith
  have h5 : b * (B - A) ≤ σ * (t - s1) := by
    have e : b * (B - A) = (t - s1) * ((B - A) / (s2 - s1)) := by rw [hb_def]; ring
    rw [e, mul_comm σ]
    exact mul_le_mul_of_nonneg_left hσ (by linarith)
  have h6 : a * A + b * B = A + b * (B - A) := by
    have : a = 1 - b := by linarith
    rw [this]; ring
  linarith

/-- The atanh series: `log (1 + x) = Σ 2/(2k+1) y^(2k+1)`, `y = x/(x+2)`, for `x ≥ 0`. The
    partial sum of `K` terms is a lower bound, and adding `2 y^(2K+1) / ((2K+1)(1 - y²))` gives an
    upper bound. -/
theorem log_one_add_mem {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    let y := x / (x + 2)
    let S := ∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1)
    S ≤ log (1 + x) ∧ log (1 + x) ≤ S + 2 * y ^ (2 * K + 1) / ((2 * K + 1) * (1 - y ^ 2)) := by
  intro y S
  have hs := hasSum_log_one_add hx
  have hy0 : 0 ≤ y := div_nonneg hx (by linarith)
  have hy1 : y < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hterm : ∀ k : ℕ, 0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1) := fun k => by positivity
  refine ⟨sum_le_hasSum (Finset.range K) (fun k _ => hterm k) hs, ?_⟩
  -- tail: Σ_{k ≥ K} 2/(2k+1) y^(2k+1) ≤ 2/(2K+1) y^(2K+1) Σ_j (y²)^j
  have htail := (hasSum_nat_add_iff' K).2 hs
  have hy2 : y ^ 2 < 1 := by nlinarith
  have hgeom : HasSum (fun j : ℕ => 2 * (1 / (2 * (K : ℝ) + 1)) * y ^ (2 * K + 1) * (y ^ 2) ^ j)
      (2 * (1 / (2 * (K : ℝ) + 1)) * y ^ (2 * K + 1) * (1 - y ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left _
  have hle : ∀ j : ℕ, (2 : ℝ) * (1 / (2 * ((j + K : ℕ) : ℝ) + 1)) * y ^ (2 * (j + K) + 1) ≤
      2 * (1 / (2 * (K : ℝ) + 1)) * y ^ (2 * K + 1) * (y ^ 2) ^ j := by
    intro j
    have e : y ^ (2 * (j + K) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ j := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [e]
    have : (1 : ℝ) / (2 * ((j + K : ℕ) : ℝ) + 1) ≤ 1 / (2 * (K : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hp : 0 ≤ y ^ (2 * K + 1) * (y ^ 2) ^ j := by positivity
    nlinarith
  have := hasSum_le hle htail hgeom
  have hfin : log (1 + x) - S ≤ 2 * (1 / (2 * (K : ℝ) + 1)) * y ^ (2 * K + 1) * (1 - y ^ 2)⁻¹ := by
    simpa [S] using this
  have h1y : 0 < 1 - y ^ 2 := by linarith
  have e2 : 2 * (1 / (2 * (K : ℝ) + 1)) * y ^ (2 * K + 1) * (1 - y ^ 2)⁻¹ =
      2 * y ^ (2 * K + 1) / ((2 * K + 1) * (1 - y ^ 2)) := by
    field_simp
  linarith

end InfoTheory.HLL40
