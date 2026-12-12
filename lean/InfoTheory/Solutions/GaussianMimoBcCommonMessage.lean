import InfoTheory.Problems.GaussianMimoBcCommonMessage
import InfoTheory.PaperProofs.GaussianLogDetSupport
import InfoTheory.Known.GaussianAchievability

/-!
# Disproof: the superposition + dirty-paper region is not the three-receiver capacity region

Witness: `t = r = 2`, `P = 4`,
`H₀ = I`, `H₁ = [[1,0],[0,0]]`, `H₂ = [[1,10],[0,1]]` (receivers indexed `0, 1, 2`).

* **Achievability** (`isAchievable_witness`). Send the common message on antenna 0 with an AWGN
  code of power 3 and receiver 0's private message on antenna 1 with an AWGN code of power 1.
  Receivers 0 and 1 read `M₀` from their first row; receiver 0 reads `M₁` from its second row.
  Receiver 2 first decodes `M₁` from its second row `x₂ + z`, subtracts `10·x₂(M̂₁)` from its first
  row and then decodes `M₀` from `x₁ + z`. Hence `p = (½log₂ 3.99, ½log₂ 1.99, 0, 0)` is
  achievable (`½ log₂ 4` and `½ log₂ 2` are the two AWGN capacities).
* **Exclusion** (`rate_bound`). Every rate vector of one Gaussian superposition–DPC scheme obeys
  `R₀ + R₁/2 ≤ ¼ log₂ 31`, while `ℓ(p) = ¼ log₂(3.99²·1.99) = ¼ log₂ 31.68…`. The half-space is
  closed and convex, so it contains `gaussianRegion`.

  Proof of the bound: by determinant submodularity (`GaussianLogDetSupport`) the other private
  layers only hurt, so `R₀ + R₁/2 ≤ min(c₁, c₂) + ¼ log₂ det(I + Q)` with `cₖ` the cloud rate of
  receiver `k` against receiver 0's layer `Q` alone. With `K = [[k₁,v],[v,k₂]]`,
  `Q = [[q₁,w],[w,q₂]]`, `s = k₁ + q₁`, either `(1+s)² det(I+Q) ≤ 31 (1+q₁)²` (receiver 1 is the
  bottleneck), or else `q₁ < 1/31`, `|s − 3| < 0.58`, `k₂ < 0.086`, `q₂ > 0.47`, and then
  receiver 2's determinant ratio is at most `2` and `det(I+Q) ≤ 3`, so `4·3 ≤ 31`
  (`core_dichotomy`).
-/

open Matrix MeasureTheory
open scoped ENNReal

namespace InfoTheory.Solutions.GaussianMimoBcCommonMessage

open InfoTheory InfoTheory.Problems.GaussianMimoBcCommonMessage
open InfoTheory.PaperProofs.GaussianLogDetSupport

/-- The witness channel. -/
noncomputable def Hw : Gains 2 2 := ![1, !![1, 0; 0, 0], !![1, 10; 0, 1]]

/-! ### Log helpers -/

private theorem log2_mul'' {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2; rw [Real.log_mul hx.ne' hy.ne', add_div]

private theorem log2_le_log2'' {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos one_lt_two).le

/-- `x² y ≤ 31 z²` ⟹ `2 log₂ x + log₂ y ≤ log₂ 31 + 2 log₂ z`. -/
private theorem log2_combo {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x ^ 2 * y ≤ 31 * z ^ 2) : 2 * log2 x + log2 y ≤ log2 31 + 2 * log2 z := by
  have h1 := log2_le_log2'' (by positivity) h
  rw [log2_mul'' (by positivity) hy, log2_mul'' (by norm_num) (by positivity), pow_two,
    pow_two, log2_mul'' hx hx, log2_mul'' hz hz] at h1
  linarith

/-! ### The core real-variable dichotomy -/

/-- Determinant of receiver 2's output covariance `det(I + H₂ A H₂ᵀ)` for symmetric `A`. -/
def d3 (a b c : ℝ) : ℝ := 1 + a + 20 * b + 101 * c + a * c - b ^ 2

theorem core_dichotomy {k₁ v k₂ q₁ w q₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hv : v ^ 2 ≤ k₁ * k₂) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hw : w ^ 2 ≤ q₁ * q₂)
    (htr : k₁ + k₂ + q₁ + q₂ ≤ 4) :
    (1 + (k₁ + q₁)) ^ 2 * ((1 + q₁) * (1 + q₂) - w ^ 2) ≤ 31 * (1 + q₁) ^ 2 ∨
    d3 (k₁ + q₁) (v + w) (k₂ + q₂) ^ 2 * ((1 + q₁) * (1 + q₂) - w ^ 2) ≤
      31 * d3 q₁ w q₂ ^ 2 := by
  by_cases hA : (1 + (k₁ + q₁)) ^ 2 * ((1 + q₁) * (1 + q₂) - w ^ 2) ≤ 31 * (1 + q₁) ^ 2
  · exact Or.inl hA
  right
  push Not at hA
  set s := k₁ + q₁ with hs
  have hs0 : 0 ≤ s := by linarith
  have hw0 := sq_nonneg w
  have hdQ : (1 + q₁) * (1 + q₂) - w ^ 2 ≤ (1 + q₁) * (1 + q₂) := by linarith
  have hq1p : 0 < 1 + q₁ := by linarith
  have h1 : 31 * (1 + q₁) < (1 + s) ^ 2 * (1 + q₂) := by
    have h' : (31 * (1 + q₁)) * (1 + q₁) < ((1 + s) ^ 2 * (1 + q₂)) * (1 + q₁) := by
      have := mul_le_mul_of_nonneg_left hdQ (sq_nonneg (1 + s))
      nlinarith only [this, hA]
    exact lt_of_mul_lt_mul_right h' hq1p.le
  have hq2 : 1 + q₂ ≤ 5 - s - k₂ := by linarith
  have hid : (1 + s) ^ 2 * (5 - s - k₂) = 32 - (s - 3) ^ 2 * (s + 3) - (1 + s) ^ 2 * k₂ := by
    ring
  have h2 : 31 * (1 + q₁) + (s - 3) ^ 2 * (s + 3) + (1 + s) ^ 2 * k₂ < 32 := by
    have := mul_le_mul_of_nonneg_left hq2 (sq_nonneg (1 + s))
    linarith
  have hA1 : 0 ≤ (s - 3) ^ 2 * (s + 3) := mul_nonneg (sq_nonneg _) (by linarith)
  have hA2 : 0 ≤ (1 + s) ^ 2 * k₂ := mul_nonneg (sq_nonneg _) hk₂
  have hq1 : q₁ < 1 / 31 := by linarith
  have hs3 : (s - 3) ^ 2 * 3 < 1 := by
    have := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ s + 3 by linarith) (sq_nonneg (s - 3))
    linarith
  have hshi : s ≤ 3.58 := by
    by_contra hc; push Not at hc
    have : (0.58 : ℝ) * 0.58 < (s - 3) * (s - 3) :=
      mul_lt_mul'' (by linarith) (by linarith) (by norm_num) (by norm_num)
    nlinarith only [this, hs3]
  have hslo : 2.42 ≤ s := by
    by_contra hc; push Not at hc
    have : (0.58 : ℝ) * 0.58 < (3 - s) * (3 - s) :=
      mul_lt_mul'' (by linarith) (by linarith) (by norm_num) (by norm_num)
    nlinarith only [this, hs3]
  have hsq1 : 11.6964 ≤ (1 + s) ^ 2 := by nlinarith only [hslo]
  have hsq2 : (1 + s) ^ 2 ≤ 20.9764 := by nlinarith only [hshi, hs0]
  have hk2 : k₂ ≤ 0.0856 := by
    have := mul_le_mul_of_nonneg_right hsq1 hk₂
    linarith
  have hq2lo : 0.47 ≤ q₂ := by
    have := mul_le_mul_of_nonneg_right hsq2 (show (0 : ℝ) ≤ 1 + q₂ by linarith)
    linarith
  have hq2hi : q₂ ≤ 1.58 := by linarith
  have hk1 : k₁ ≤ 3.58 := by linarith
  have hw2 : w ^ 2 ≤ 0.052 := by
    have := mul_le_mul hq1.le hq2hi hq₂ (by norm_num)
    linarith
  have hwlo : -0.23 ≤ w := by nlinarith only [hw2]
  have hwhi : w ≤ 0.23 := by nlinarith only [hw2]
  have hv2 : v ^ 2 ≤ 0.307 := by
    have := mul_le_mul hk1 hk2 hk₂ (by norm_num)
    linarith
  have hvlo : -0.56 ≤ v := by nlinarith only [hv2]
  have hvhi : v ≤ 0.56 := by nlinarith only [hv2]
  have hq12 := mul_nonneg hq₁ hq₂
  have hQpos : 0 < d3 q₁ w q₂ := by unfold d3; linarith
  have hvw : (v + w) ^ 2 ≤ 0.6241 := by
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ 0.79 - (v + w) by linarith)
      (show (0 : ℝ) ≤ 0.79 + (v + w) by linarith)]
  have hSpos : 0 ≤ d3 s (v + w) (k₂ + q₂) := by
    unfold d3
    have := mul_nonneg hs0 (add_nonneg hk₂ hq₂)
    linarith
  have hratio : d3 s (v + w) (k₂ + q₂) ≤ 2 * d3 q₁ w q₂ := by
    unfold d3
    have e1 := mul_nonneg (show (0 : ℝ) ≤ 3.58 - s by linarith) hq₂
    have e2 := mul_nonneg (show (0 : ℝ) ≤ 3.58 - s by linarith) hk₂
    have e3 := sq_nonneg (v + w)
    nlinarith only [e1, e2, e3, hq12, hw2, hwlo, hvhi, hq2lo, hk2, hq₁, hshi]
  have hdQ3 : (1 + q₁) * (1 + q₂) - w ^ 2 ≤ 3 := by
    have := mul_le_mul (show 1 + q₁ ≤ 1 + 1 / 31 by linarith)
      (show 1 + q₂ ≤ 2.58 by linarith) (by linarith) (by norm_num)
    linarith
  have hdQ0 : 0 ≤ (1 + q₁) * (1 + q₂) - w ^ 2 := by nlinarith only [hw, hq₁, hq₂]
  have hsq : d3 s (v + w) (k₂ + q₂) ^ 2 ≤ (2 * d3 q₁ w q₂) ^ 2 :=
    pow_le_pow_left₀ hSpos hratio 2
  calc d3 s (v + w) (k₂ + q₂) ^ 2 * ((1 + q₁) * (1 + q₂) - w ^ 2)
      ≤ (2 * d3 q₁ w q₂) ^ 2 * 3 :=
        mul_le_mul hsq hdQ3 hdQ0 (by positivity)
    _ ≤ 31 * d3 q₁ w q₂ ^ 2 := by nlinarith only [sq_nonneg (d3 q₁ w q₂)]

/-! ### Explicit determinants of the three receivers -/

theorem det_H0 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 + Hw 0 * A * (Hw 0)ᵀ).det = (1 + A 0 0) * (1 + A 1 1) - A 0 1 * A 1 0 := by
  simp [Hw, Matrix.det_fin_two]

theorem gram_H1 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Hw 1 * A * (Hw 1)ᵀ = !![A 0 0, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hw, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem gram_H2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Hw 2 * A * (Hw 2)ᵀ = !![A 0 0 + 10 * A 1 0 + 10 * (A 0 1 + 10 * A 1 1),
      A 0 1 + 10 * A 1 1; A 1 0 + 10 * A 1 1, A 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hw, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

theorem det_H1 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 + Hw 1 * A * (Hw 1)ᵀ).det = 1 + A 0 0 := by
  rw [gram_H1, det_one_add_fin_two]
  simp

theorem det_H2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 + Hw 2 * A * (Hw 2)ᵀ).det =
      (1 + (A 0 0 + 10 * A 1 0 + 10 * (A 0 1 + 10 * A 1 1))) * (1 + A 1 1) -
        (A 0 1 + 10 * A 1 1) * (A 1 0 + 10 * A 1 1) := by
  rw [gram_H2, det_one_add_fin_two]
  simp

/-! ### Exclusion -/

private theorem sum_three (Q : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) :
    ∑ j, Q j = Q 0 + (Q 1 + Q 2) := by
  rw [Fin.sum_univ_three, add_assoc]

/-- **Every single-scheme rate vector obeys `R₀ + R₁/2 ≤ ¼ log₂ 31`.** -/
theorem rate_bound {R : Rates} (hR : InGaussianRegion Hw 4 R) :
    R 0 + R 1 / 2 ≤ log2 31 / 4 := by
  obtain ⟨π, K, Q, a, hK, hQ, htr, hR0, hpriv, hcloud⟩ := hR
  have hE : (Q 1 + Q 2).PosSemidef := (hQ 1).add (hQ 2)
  have hL : (laterCov π Q 0).PosSemidef :=
    posSemidef_sum _ fun j _ => hQ j
  -- receiver 0's private rate is at most `½ ψ₀(Q₀)`
  have hp := (hpriv 0)
  obtain ⟨ha0, -, hpr⟩ := hp
  have hsub0 := logDet_gram_subadditive (Hw 0) (hQ 0) hL
  have hprivle : R 1 - a 0 ≤ halfLogDet (Hw 0) (Q 0) := by
    have : privateRate Hw π Q 0 ≤ halfLogDet (Hw 0) (Q 0) := by
      unfold privateRate halfLogDet
      linarith
    exact (show R (Fin.succ 0) = R 1 from rfl) ▸ hpr.trans this
  -- the cloud constraints against receiver 0's layer alone
  have hsuma : a 0 ≤ ∑ j, a j := by
    rw [Fin.sum_univ_three]; linarith [(hpriv 1).1, (hpriv 2).1]
  have hcl : ∀ k, R 0 + a 0 ≤
      halfLogDet (Hw k) (Q 0 + K) - halfLogDet (Hw k) (Q 0) := by
    intro k
    have h1 := hcloud k
    have h2 := logDet_gram_submodular (Hw k) (hQ 0) hK hE
    unfold cloudRate halfLogDet at h1
    unfold halfLogDet
    rw [sum_three] at h1
    have e1 : K + (Q 0 + (Q 1 + Q 2)) = Q 0 + K + (Q 1 + Q 2) := by abel
    rw [e1] at h1
    linarith
  -- entries
  obtain ⟨k0, k1, ks, kd⟩ := psd2_entries hK
  obtain ⟨q0, q1, qs, qd⟩ := psd2_entries (hQ 0)
  have htr' : K 0 0 + K 1 1 + Q 0 0 0 + Q 0 1 1 ≤ 4 := by
    have t1 := (hQ 1).trace_nonneg
    have t2 := (hQ 2).trace_nonneg
    rw [sum_three, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add] at htr
    simp only [Matrix.trace_fin_two] at htr t1 t2
    linarith
  have hdich := core_dichotomy k0 k1 kd q0 q1 qd htr'
  -- the three determinants
  have dQ : (1 + Hw 0 * Q 0 * (Hw 0)ᵀ).det =
      (1 + Q 0 0 0) * (1 + Q 0 1 1) - Q 0 0 1 ^ 2 := by rw [det_H0, qs]; ring
  have dQpos : 0 < (1 + Q 0 0 0) * (1 + Q 0 1 1) - Q 0 0 1 ^ 2 := by
    rw [← dQ]; linarith [one_le_det_one_add_gram (Hw 0) (hQ 0)]
  have c1S : (1 + Hw 1 * (Q 0 + K) * (Hw 1)ᵀ).det = 1 + (K 0 0 + Q 0 0 0) := by
    rw [det_H1]; simp [Matrix.add_apply]; ring
  have c1Q : (1 + Hw 1 * Q 0 * (Hw 1)ᵀ).det = 1 + Q 0 0 0 := det_H1 _
  have c2S : (1 + Hw 2 * (Q 0 + K) * (Hw 2)ᵀ).det =
      d3 (K 0 0 + Q 0 0 0) (K 0 1 + Q 0 0 1) (K 1 1 + Q 0 1 1) := by
    rw [det_H2]; simp only [Matrix.add_apply, ks, qs]; unfold d3; ring
  have c2Q : (1 + Hw 2 * Q 0 * (Hw 2)ᵀ).det = d3 (Q 0 0 0) (Q 0 0 1) (Q 0 1 1) := by
    rw [det_H2, qs]; unfold d3; ring
  have p2S : 0 < d3 (K 0 0 + Q 0 0 0) (K 0 1 + Q 0 0 1) (K 1 1 + Q 0 1 1) := by
    rw [← c2S]; linarith [one_le_det_one_add_gram (Hw 2) ((hQ 0).add hK)]
  have p2Q : 0 < d3 (Q 0 0 0) (Q 0 0 1) (Q 0 1 1) := by
    rw [← c2Q]; linarith [one_le_det_one_add_gram (Hw 2) (hQ 0)]
  have hc1 := hcl 1
  have hc2 := hcl 2
  unfold halfLogDet at hc1 hc2 hprivle
  rw [c1S, c1Q] at hc1
  rw [c2S, c2Q] at hc2
  rw [dQ] at hprivle
  have hR1 : R 0 + R 1 / 2 ≤ R 0 + a 0 + (R 1 - a 0) / 2 := by linarith
  rcases hdich with h | h
  · have := log2_combo (by linarith) dQpos (by linarith) h
    linarith
  · have := log2_combo p2S dQpos p2Q h
    linarith

/-- The closed convex hull of the scheme rates obeys the same bound. -/
theorem gaussianRegion_subset :
    gaussianRegion Hw 4 ⊆ {R : Rates | R 0 + R 1 / 2 ≤ log2 31 / 4} := by
  have hconv : Convex ℝ {R : Rates | R 0 + R 1 / 2 ≤ log2 31 / 4} := by
    intro x hx y hy α β hα hβ hαβ
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    have e : α * (log2 31 / 4) + β * (log2 31 / 4) = log2 31 / 4 := by
      rw [← add_mul, hαβ, one_mul]
    linarith [mul_le_mul_of_nonneg_left hx hα, mul_le_mul_of_nonneg_left hy hβ]
  have hclosed : IsClosed {R : Rates | R 0 + R 1 / 2 ≤ log2 31 / 4} :=
    isClosed_le (by fun_prop) continuous_const
  exact closure_minimal (convexHull_min (fun R hR => rate_bound hR) hconv) hclosed

/-! ### Achievability: two AWGN codes and successive cancellation at receiver 2 -/

/-- Row `j` (antenna `j`) of a block of received `2`-vectors. -/
def row (j : Fin 2) {n : ℕ} (y : Fin n → Fin 2 → ℝ) : Fin n → ℝ := fun i => y i j

theorem measurable_row (j : Fin 2) {n : ℕ} : Measurable (row j (n := n)) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- Each antenna row of the MIMO noise is the scalar AWGN noise `N(0,1)^{⊗n}`. -/
theorem map_row (j : Fin 2) (n : ℕ) : (mimoNoise n 2).map (row j) = awgnNoise n 1 := by
  have hpres : MeasurePreserving (fun (y : Fin n → Fin 2 → ℝ) (i : Fin n) => Function.eval j (y i))
      (mimoNoise n 2)
      (Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) :=
    measurePreserving_pi _ _ fun _ =>
      measurePreserving_eval (μ := fun _ : Fin 2 => ProbabilityTheory.gaussianReal 0 1) j
  have h := hpres.map_eq
  unfold awgnNoise; change Measure.map (fun y i => y i j) (mimoNoise n 2) = _
  simpa [Real.toNNReal_one] using h

theorem noise_row_le (j : Fin 2) {n : ℕ} (S : Set (Fin n → ℝ)) :
    mimoNoise n 2 (row j ⁻¹' S) ≤ awgnNoise n 1 S := by
  rw [← map_row j n]
  exact Measure.le_map_apply (measurable_row j).aemeasurable S

/-- Receiver-`k` decoder for the common message: receiver 2 cancels `10·x₂(M̂₁)` first. -/
noncomputable def dec0 {n M₀ M₁ : ℕ} (D0 : AwgnCode n M₀) (D1 : AwgnCode n M₁) (k : Fin 3) :
    (Fin n → Fin 2 → ℝ) → Fin M₀ :=
  if k = 2 then fun y => D0.decoder (fun i => y i 0 - 10 * D1.encoder (D1.decoder (row 1 y)) i)
  else fun y => D0.decoder (row 0 y)

theorem measurable_dec0 {n M₀ M₁ : ℕ} (D0 : AwgnCode n M₀) (D1 : AwgnCode n M₁) (k : Fin 3) :
    Measurable (dec0 D0 D1 k) := by
  unfold dec0
  split_ifs
  · refine D0.measurable_decoder.comp (measurable_pi_iff.mpr fun i => ?_)
    have hm : Measurable fun y : Fin n → Fin 2 → ℝ => D1.encoder (D1.decoder (row 1 y)) i :=
      (measurable_of_finite fun m => D1.encoder m i).comp
        (D1.measurable_decoder.comp (measurable_row 1))
    have h0 : Measurable fun y : Fin n → Fin 2 → ℝ => y i 0 :=
      (measurable_pi_apply 0).comp (measurable_pi_apply i)
    exact h0.sub (hm.const_mul 10)
  · exact D0.measurable_decoder.comp (measurable_row 0)

/-- Receiver-`k` private-message decoder (only receiver 0 has a nontrivial private message). -/
noncomputable def decP {n : ℕ} {M : Fin 3 → ℕ} (hpos : ∀ k, 0 < M k) (D1 : AwgnCode n (M 0))
    (k : Fin 3) : (Fin n → Fin 2 → ℝ) → Fin (M k) :=
  if h : k = 0 then fun y => Fin.cast (congrArg M h.symm) (D1.decoder (row 1 y))
  else fun _ => ⟨0, hpos k⟩

theorem measurable_decP {n : ℕ} {M : Fin 3 → ℕ} (hpos : ∀ k, 0 < M k) (D1 : AwgnCode n (M 0))
    (k : Fin 3) : Measurable (decP hpos D1 k) := by
  unfold decP
  split_ifs with h
  · exact (measurable_of_finite (fun a : Fin (M 0) => Fin.cast (congrArg M h.symm) a)).comp (D1.measurable_decoder.comp (measurable_row 1))
  · exact measurable_const

/-- The witness code: antenna 0 carries `M₀` (code `D0`), antenna 1 carries `M₁` (code `D1`). -/
noncomputable def witnessCode {n M₀ : ℕ} {M : Fin 3 → ℕ} (hpos : ∀ k, 0 < M k)
    (D0 : AwgnCode n M₀) (D1 : AwgnCode n (M 0)) : Code n 2 2 M₀ M where
  enc m₀ m i j := if j = 0 then D0.encoder m₀ i else D1.encoder (m 0) i
  dec k y := (dec0 D0 D1 k y, decP hpos D1 k y)
  measurable_dec k := (measurable_dec0 D0 D1 k).prodMk (measurable_decP hpos D1 k)

theorem mulVec_H0 (x : Fin 2 → ℝ) : Hw 0 *ᵥ x = x := by simp [Hw]

theorem mulVec_H1 (x : Fin 2 → ℝ) : (Hw 1 *ᵥ x) 0 = x 0 := by
  simp [Hw, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mulVec_H2_0 (x : Fin 2 → ℝ) : (Hw 2 *ᵥ x) 0 = x 0 + 10 * x 1 := by
  simp [Hw, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mulVec_H2_1 (x : Fin 2 → ℝ) : (Hw 2 *ᵥ x) 1 = x 1 := by
  simp [Hw, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Every receiver errs only if one of the two scalar AWGN decoders errs. -/
theorem witness_errorProb_le {n M₀ : ℕ} {M : Fin 3 → ℕ} (hpos : ∀ k, 0 < M k)
    (h1 : M 1 = 1) (h2 : M 2 = 1) (D0 : AwgnCode n M₀) (D1 : AwgnCode n (M 0)) (k : Fin 3)
    (m₀ : Fin M₀) (m : ∀ j, Fin (M j)) :
    (witnessCode hpos D0 D1).errorProb Hw k m₀ m ≤
      awgnErrorProb D0 1 m₀ + awgnErrorProb D1 1 (m 0) := by
  unfold Code.errorProb awgnErrorProb
  set C := witnessCode hpos D0 D1
  have hsub : {z : Fin n → Fin 2 → ℝ | C.dec k (fun i => Hw k *ᵥ C.enc m₀ m i + z i) ≠ (m₀, m k)}
      ⊆ row 0 ⁻¹' {w | D0.decoder (D0.encoder m₀ + w) ≠ m₀} ∪
        row 1 ⁻¹' {w | D1.decoder (D1.encoder (m 0) + w) ≠ m 0} := by
    intro z hz
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_not] at hnot
    obtain ⟨e0, e1⟩ := hnot
    apply hz
    set y : Fin n → Fin 2 → ℝ := fun i => Hw k *ᵥ C.enc m₀ m i + z i with hy
    have hx0 : ∀ i, C.enc m₀ m i 0 = D0.encoder m₀ i := fun i => by simp [C, witnessCode]
    have hx1 : ∀ i, C.enc m₀ m i 1 = D1.encoder (m 0) i := fun i => by simp [C, witnessCode]
    fin_cases k
    · -- receiver 0 (identity channel)
      have r0 : row 0 y = D0.encoder m₀ + row 0 z := by
        funext i; simp [y, row, mulVec_H0, hx0]
      have r1 : row 1 y = D1.encoder (m 0) + row 1 z := by
        funext i; simp [y, row, mulVec_H0, hx1]
      show (dec0 D0 D1 0 y, decP hpos D1 0 y) = (m₀, m 0)
      simp only [dec0, decP, show ((0 : Fin 3) = 2) = False by decide, ite_false, dite_eq_left, r0, r1,
        e0, e1]
      simp
    · -- receiver 1
      have r0 : row 0 y = D0.encoder m₀ + row 0 z := by
        funext i; simp [y, row, mulVec_H1, hx0]
      show (dec0 D0 D1 1 y, decP hpos D1 1 y) = (m₀, m 1)
      refine Prod.ext ?_ ?_
      · simp only [dec0, show ((1 : Fin 3) = 2) = False by decide, ite_false, r0, e0]
      · apply Fin.ext
        have := (m 1).isLt
        simp only [decP, show ((1 : Fin 3) = 0) = False by decide, dite_false]
        omega
    · -- receiver 2: decode `M₁` from row 1, cancel it from row 0
      have r1 : row 1 y = D1.encoder (m 0) + row 1 z := by
        funext i; simp [y, row, mulVec_H2_1, hx1]
      have r0 : (fun i => y i 0 - 10 * D1.encoder (D1.decoder (row 1 y)) i) =
          D0.encoder m₀ + row 0 z := by
        funext i; rw [r1, e1]; simp [y, row, mulVec_H2_0, hx0, hx1]; ring
      show (dec0 D0 D1 2 y, decP hpos D1 2 y) = (m₀, m 2)
      refine Prod.ext ?_ ?_
      · simp only [dec0, ite_true]
        rw [r0, e0]
      · apply Fin.ext
        have := (m 2).isLt
        simp only [decP, show ((2 : Fin 3) = 0) = False by decide, dite_false]
        omega
  calc mimoNoise n 2 {z | C.dec k (fun i => Hw k *ᵥ C.enc m₀ m i + z i) ≠ (m₀, m k)}
      ≤ mimoNoise n 2 (row 0 ⁻¹' {w | D0.decoder (D0.encoder m₀ + w) ≠ m₀}) +
        mimoNoise n 2 (row 1 ⁻¹' {w | D1.decoder (D1.encoder (m 0) + w) ≠ m 0}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ _ := add_le_add (noise_row_le 0 _) (noise_row_le 1 _)

/-- Averaging: the average error at every receiver is at most the sum of the two AWGN average
    errors. -/
theorem avg_le {M₀ : ℕ} {M : Fin 3 → ℕ} (h1 : M 1 = 1) (h2 : M 2 = 1) (hM₀ : 0 < M₀)
    (hM : 0 < M 0) (err : Fin M₀ → (∀ j, Fin (M j)) → ℝ≥0∞) (e0 : Fin M₀ → ℝ≥0∞)
    (e1 : Fin (M 0) → ℝ≥0∞) (h : ∀ m₀ m, err m₀ m ≤ e0 m₀ + e1 (m 0)) :
    ((M₀ * ∏ j, M j : ℕ) : ℝ≥0∞)⁻¹ * ∑ m₀, ∑ m, err m₀ m ≤
      (M₀ : ℝ≥0∞)⁻¹ * ∑ m₀, e0 m₀ + ((M 0 : ℕ) : ℝ≥0∞)⁻¹ * ∑ a, e1 a := by
  have hprod : ∏ j, M j = M 0 := by rw [Fin.prod_univ_three, h1, h2]; ring
  have hcard : Fintype.card (∀ j, Fin (M j)) = M 0 := by
    rw [Fintype.card_pi]; simp only [Fintype.card_fin]; exact hprod
  have hcard' : Fintype.card (∀ i : Fin 2, Fin (M i.succ)) = 1 := by
    rw [Fintype.card_pi]; simp [Fin.prod_univ_two, h1, h2]
  have hs1 : ∀ m₀, ∑ m : (∀ j, Fin (M j)), e0 m₀ = ((M 0 : ℕ) : ℝ≥0∞) * e0 m₀ := by
    intro m₀; rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  have hs2 : ∑ m : (∀ j, Fin (M j)), e1 (m 0) = ∑ a, e1 a := by
    rw [← (Fin.consEquiv (fun j => Fin (M j))).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Finset.sum_const, Finset.card_univ,
      hcard', one_smul]
  have hle : ∑ m₀, ∑ m, err m₀ m ≤
      ((M 0 : ℕ) : ℝ≥0∞) * ∑ m₀, e0 m₀ + (M₀ : ℝ≥0∞) * ∑ a, e1 a := by
    calc ∑ m₀, ∑ m, err m₀ m ≤ ∑ m₀ : Fin M₀, ∑ m : (∀ j, Fin (M j)), (e0 m₀ + e1 (m 0)) :=
          Finset.sum_le_sum fun m₀ _ => Finset.sum_le_sum fun m _ => h m₀ m
      _ = _ := by
          simp only [Finset.sum_add_distrib, hs1, hs2, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have ha0 : (M₀ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM₀.ne'
  have hb0 : ((M 0 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
  have hat : (M₀ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hbt : ((M 0 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hprod, Nat.cast_mul, ENNReal.mul_inv (Or.inl ha0) (Or.inl hat)]
  calc (M₀ : ℝ≥0∞)⁻¹ * ((M 0 : ℕ) : ℝ≥0∞)⁻¹ * ∑ m₀, ∑ m, err m₀ m
      ≤ (M₀ : ℝ≥0∞)⁻¹ * ((M 0 : ℕ) : ℝ≥0∞)⁻¹ *
          (((M 0 : ℕ) : ℝ≥0∞) * ∑ m₀, e0 m₀ + (M₀ : ℝ≥0∞) * ∑ a, e1 a) := by gcongr
    _ = (((M 0 : ℕ) : ℝ≥0∞)⁻¹ * ((M 0 : ℕ) : ℝ≥0∞)) * ((M₀ : ℝ≥0∞)⁻¹ * ∑ m₀, e0 m₀) +
          ((M₀ : ℝ≥0∞)⁻¹ * (M₀ : ℝ≥0∞)) * (((M 0 : ℕ) : ℝ≥0∞)⁻¹ * ∑ a, e1 a) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hb0 hbt, ENNReal.inv_mul_cancel ha0 hat, one_mul,
          one_mul]

/-- The excluded rate point `p = (½ log₂ 3.99, ½ log₂ 1.99, 0, 0)`. -/
noncomputable def pw : Rates := ![log2 (399 / 100) / 2, log2 (199 / 100) / 2, 0, 0]

private theorem log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx hxy) (Real.log_pos one_lt_two)

private theorem log2_nonneg' {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log2 x :=
  div_nonneg (Real.log_nonneg hx) (Real.log_pos one_lt_two).le

theorem msgCount_zero (n : ℕ) : msgCount n 0 = 1 := by simp [msgCount]

theorem pw0 : pw 0 = log2 (399 / 100) / 2 := rfl
theorem pw1 : pw 1 = log2 (199 / 100) / 2 := rfl
theorem pw2 : pw 2 = 0 := rfl
theorem pw3 : pw 3 = 0 := rfl

/-- **Achievability of the witness point.** -/
theorem isAchievable_witness : IsAchievable Hw 4 pw := by
  have hp0 : 0 ≤ pw 0 := by
    rw [pw0]; exact div_nonneg (log2_nonneg' (by norm_num)) (by norm_num)
  have hp1 : 0 ≤ pw (Fin.succ 0) := by
    rw [show pw (Fin.succ 0) = pw 1 from rfl, pw1]
    exact div_nonneg (log2_nonneg' (by norm_num)) (by norm_num)
  refine ⟨fun j => ?_, fun δ hδ => ?_⟩
  · fin_cases j
    · exact hp0
    · exact hp1
    · exact (pw2).ge
    · exact (pw3).ge
  have hc0 : pw 0 < awgnCapacityFormula 3 1 := by
    rw [pw0, awgnCapacityFormula]
    have := log2_lt_log2 (show (0 : ℝ) < 399 / 100 by norm_num)
      (show (399 / 100 : ℝ) < 1 + 3 / 1 by norm_num)
    linarith
  have hc1 : pw (Fin.succ 0) < awgnCapacityFormula 1 1 := by
    rw [show pw (Fin.succ 0) = pw 1 from rfl, pw1, awgnCapacityFormula]
    have := log2_lt_log2 (show (0 : ℝ) < 199 / 100 by norm_num)
      (show (199 / 100 : ℝ) < 1 + 1 / 1 by norm_num)
    linarith
  obtain ⟨-, hA0⟩ := Known.GaussianAchievability.isAwgnAchievable_of_lt_capacity
    (N := 1) (P := 3) one_pos (by norm_num) hp0 hc0
  obtain ⟨-, hA1⟩ := Known.GaussianAchievability.isAwgnAchievable_of_lt_capacity
    (N := 1) (P := 1) one_pos (by norm_num) hp1 hc1
  obtain ⟨n₀, hn₀⟩ := hA0 (δ / 2) (by positivity)
  obtain ⟨n₁, hn₁⟩ := hA1 (δ / 2) (by positivity)
  refine ⟨max n₀ n₁, fun n hn => ?_⟩
  obtain ⟨D0, hpow0, herr0⟩ := hn₀ n (le_of_max_le_left hn)
  obtain ⟨D1, hpow1, herr1⟩ := hn₁ n (le_of_max_le_right hn)
  set M : Fin 3 → ℕ := fun k => msgCount n (pw k.succ) with hMdef
  have hpos : ∀ k, 0 < M k := fun k => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM1 : M 1 = 1 := by simp only [hMdef]; simpa [pw] using msgCount_zero n
  have hM2 : M 2 = 1 := by simp only [hMdef]; simpa [pw] using msgCount_zero n
  refine ⟨witnessCode (M₀ := msgCount n (pw 0)) (M := M) hpos D0 D1, ?_, fun k => ?_⟩
  · intro m₀ m
    have hsplit : ∀ i, ∑ j : Fin 2, ((witnessCode (M₀ := msgCount n (pw 0)) (M := M) hpos D0 D1).enc
        m₀ m i j) ^ 2 = (D0.encoder m₀ i) ^ 2 + (D1.encoder (m 0) i) ^ 2 := by
      intro i; simp [witnessCode, Fin.sum_univ_two]
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib]
    have := hpow0 m₀
    have := hpow1 (m 0)
    linarith
  · unfold Code.avgErrorProb
    unfold awgnAvgErrorProb at herr0 herr1
    have hM₀ : 0 < msgCount n (pw 0) := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine (avg_le hM1 hM2 hM₀ (hpos 0) _ (fun m₀ => awgnErrorProb D0 1 m₀)
      (fun a => awgnErrorProb D1 1 a)
      (fun m₀ m => witness_errorProb_le hpos hM1 hM2 D0 D1 k m₀ m)).trans ?_
    have e : ENNReal.ofReal δ = ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    rw [e]
    exact add_le_add herr0 herr1

theorem pw_not_mem : ¬ (pw 0 + pw 1 / 2 ≤ log2 31 / 4) := by
  rw [pw0, pw1]
  intro h
  have hlt := log2_lt_log2 (show (0 : ℝ) < 31 by norm_num)
    (show (31 : ℝ) < (399 / 100) ^ 2 * (199 / 100) by norm_num)
  rw [log2_mul'' (by positivity) (by norm_num), pow_two,
    log2_mul'' (by norm_num) (by norm_num)] at hlt
  linarith

/-- **Disproof.** On the witness channel with `P = 4`, the achievable point `pw` lies outside the
    superposition + dirty-paper region, so the capacity region is strictly larger. -/
theorem disproof : ¬ Statement := by
  intro hS
  have hp : pw ∈ capacityRegion Hw 4 := subset_closure isAchievable_witness
  rw [hS 2 2 Hw 4 (by norm_num)] at hp
  exact pw_not_mem (gaussianRegion_subset hp)

run_cmd do
  for decl in #[``core_dichotomy, ``det_H0, ``det_H1, ``det_H2, ``rate_bound,
      ``gaussianRegion_subset, ``map_row, ``witness_errorProb_le, ``avg_le,
      ``isAchievable_witness, ``disproof] do
    let axs ← Lean.collectAxioms decl
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on nonstandard axioms: {extra}"

end InfoTheory.Solutions.GaussianMimoBcCommonMessage
