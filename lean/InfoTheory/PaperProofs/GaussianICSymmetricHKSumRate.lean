import InfoTheory.Known.Certificates.GaussianInterferenceChannel

/-!
# Exact sum rate of the Gaussian Han–Kobayashi region on the symmetric weak channel

We study the frozen region `InGaussianHKRegion a a P₁ P₂` (Gaussian Han–Kobayashi with a coded
time-sharing variable and power control) for a symmetric weak cross gain `g = a² ∈ (0, 1)`.
Put `K = (1 + g)² / (4g)`.

* `sum_rate_le` (any powers `P₁, P₂ ≥ 0`): every point of the region satisfies
  `4 (R₁ + R₂) ≤ log₂(1 + P₁ + g P₂) + log₂(1 + P₂ + g P₁) + log₂ M` for every
  `M ≥ max(1/g, K²)`.  The proof averages the two sum-rate rows with a full output term
  (rows 3 and 4) phase by phase, bounds the private-signal factor by the elementary inequality
  `private_factor_le`, and applies Jensen to the full-output factors.
* `sum_rate_attained` (symmetric powers, `g ≤ g*`, `P` large): when `g³ + 5g² + 11g ≤ 1` and
  `P ≥ (1 - g³)/(g³(1 + g))`, the equal-rate point with
  `R₁ + R₂ = ½ log₂(1 + (1 + g) P) + ½ log₂ K` lies in the region (one phase, private power
  `s* = (1 - g)/(g(1 + g))`).
* `sum_rate_isGreatest`: hence on that branch the largest sum rate of the frozen region is
  exactly `½ log₂(1 + (1 + g) P) + ½ log₂ K`.

These verify the Gaussian-HK half of the symmetric high-SNR analysis in
`attempts/gaussian-interference-channel/2026-12-03-codex-wave-gaussian-ic.md` (Claim 3).
Nothing here concerns the operational capacity region.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.GaussianICSymmetricHKSumRate

open InfoTheory InfoTheory.Problems.GaussianInterferenceChannel
open InfoTheory.Known.Certificates.GaussianInterferenceChannel

/-- The private-signal factor `(g x + y - x y)(g y + x - x y) = g² A B` on `[0,1]²` is at most
    `g² max(1/g, K²)`, `K = (1+g)²/(4g)`. -/
theorem private_factor_le {g x y M : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hM1 : 1 / g ≤ M) (hM2 : ((1 + g) ^ 2 / (4 * g)) ^ 2 ≤ M) :
    (g * x + y - x * y) * (g * y + x - x * y) ≤ g ^ 2 * M := by
  set s := x + y with hs
  set w := x * y with hw
  have hG : (g * x + y - x * y) * (g * y + x - x * y) =
      g * s ^ 2 - (1 + g) * s * w + w ^ 2 + (1 - g) ^ 2 * w := by
    simp only [hs, hw]; ring
  rw [hG]
  set G : ℝ → ℝ := fun t => g * s ^ 2 - (1 + g) * s * t + t ^ 2 + (1 - g) ^ 2 * t with hGdef
  change G w ≤ g ^ 2 * M
  have hgM : g ≤ g ^ 2 * M := by
    have : g ^ 2 * (1 / g) = g := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hM1 (sq_nonneg g)]
  -- upper endpoint `w = s²/4` (symmetric phase `x = y = s/2`)
  have hup : G (s ^ 2 / 4) ≤ g ^ 2 * M := by
    have e : G (s ^ 2 / 4) = (s / 2 * (1 + g) - (s / 2) ^ 2) ^ 2 := by
      simp only [hGdef]; ring
    rw [e]
    have ht0 : 0 ≤ s / 2 * (1 + g) - (s / 2) ^ 2 := by nlinarith
    have ht1 : s / 2 * (1 + g) - (s / 2) ^ 2 ≤ (1 + g) ^ 2 / 4 := by
      nlinarith [sq_nonneg (s / 2 - (1 + g) / 2)]
    have hK : ((1 + g) ^ 2 / 4) ^ 2 = g ^ 2 * ((1 + g) ^ 2 / (4 * g)) ^ 2 := by
      field_simp
    calc (s / 2 * (1 + g) - (s / 2) ^ 2) ^ 2 ≤ ((1 + g) ^ 2 / 4) ^ 2 := by
          exact pow_le_pow_left₀ ht0 ht1 2
      _ = g ^ 2 * ((1 + g) ^ 2 / (4 * g)) ^ 2 := hK
      _ ≤ g ^ 2 * M := mul_le_mul_of_nonneg_left hM2 (sq_nonneg g)
  have hwup : w ≤ s ^ 2 / 4 := by simp only [hs, hw]; nlinarith [sq_nonneg (x - y)]
  -- convexity: `G` is a monic quadratic, so it lies below its chord on `[lo, s²/4]`
  have chord : ∀ lo : ℝ, lo ≤ w → G lo ≤ g ^ 2 * M → G w ≤ g ^ 2 * M := by
    intro lo hlo hGlo
    have hid : (s ^ 2 / 4 - lo) * G w = (s ^ 2 / 4 - w) * G lo + (w - lo) * G (s ^ 2 / 4) +
        (s ^ 2 / 4 - lo) * ((w - lo) * (w - s ^ 2 / 4)) := by
      simp only [hGdef]; ring
    rcases eq_or_lt_of_le (hlo.trans hwup) with hD | hD
    · have : w = s ^ 2 / 4 := le_antisymm hwup (hD ▸ hlo)
      rw [this]; exact hup
    · have hD' : 0 < s ^ 2 / 4 - lo := by linarith
      have h1 : (s ^ 2 / 4 - w) * G lo ≤ (s ^ 2 / 4 - w) * (g ^ 2 * M) :=
        mul_le_mul_of_nonneg_left hGlo (by linarith)
      have h2 : (w - lo) * G (s ^ 2 / 4) ≤ (w - lo) * (g ^ 2 * M) :=
        mul_le_mul_of_nonneg_left hup (by linarith)
      have h3 : (s ^ 2 / 4 - lo) * ((w - lo) * (w - s ^ 2 / 4)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hD'.le
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      have : (s ^ 2 / 4 - lo) * G w ≤ (s ^ 2 / 4 - lo) * (g ^ 2 * M) := by nlinarith
      exact le_of_mul_le_mul_left this hD'
  rcases le_total s 1 with hs1 | hs1
  · -- lower endpoint `w = 0`
    apply chord 0 (by simp only [hw]; positivity)
    have : G 0 = g * s ^ 2 := by simp only [hGdef]; ring
    rw [this]
    have hs0 : 0 ≤ s := by simp only [hs]; linarith
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs2 hg0.le]
  · -- lower endpoint `w = s - 1` (an edge of the square)
    apply chord (s - 1) (by simp only [hs, hw]; nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hy1)])
    have : G (s - 1) = g - g * (1 - g) * (s - 1) := by simp only [hGdef]; ring
    rw [this]
    have h := mul_nonneg (mul_nonneg hg0.le (sub_nonneg.2 hg1.le)) (sub_nonneg.2 hs1)
    linarith

/-- Per-phase bound: the sum of the two full-output sum-rate rows (rows 3 and 4 of the compact
    HK region) in one phase with common powers `c₁, c₂` and private powers `u, v` is at most
    `C(p₁ + g p₂) + C(p₂ + g p₁) + ½ log₂ M`, where `pⱼ` are the phase's total powers. -/
theorem phase_rows_le {g c₁ u c₂ v M : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hc₁ : 0 ≤ c₁) (hu : 0 ≤ u) (hc₂ : 0 ≤ c₂) (hv : 0 ≤ v)
    (hM1 : 1 / g ≤ M) (hM2 : ((1 + g) ^ 2 / (4 * g)) ^ 2 ≤ M) :
    cap ((c₁ + u + g * c₂) / (1 + g * v)) + cap (v / (1 + g * u)) +
      (cap (u / (1 + g * v)) + cap ((c₂ + v + g * c₁) / (1 + g * u))) ≤
    cap ((c₁ + u + g * (c₂ + v)) / 1) + cap ((c₂ + v + g * (c₁ + u)) / 1) + log2 M / 2 := by
  set N₁ := 1 + g * v with hN₁
  set N₂ := 1 + g * u with hN₂
  have hN₁p : 0 < N₁ := by positivity
  have hN₂p : 0 < N₂ := by positivity
  have hMp : 0 < M := lt_of_lt_of_le (by positivity) hM1
  -- the private factor
  have hpriv : (N₁ + u) * (N₂ + v) / (N₁ ^ 2 * N₂ ^ 2) ≤ M := by
    have hx0 : 0 ≤ 1 / N₂ := by positivity
    have hx1 : 1 / N₂ ≤ 1 := by rw [div_le_one hN₂p]; simp only [hN₂]; nlinarith
    have hy0 : 0 ≤ 1 / N₁ := by positivity
    have hy1 : 1 / N₁ ≤ 1 := by rw [div_le_one hN₁p]; simp only [hN₁]; nlinarith
    have := private_factor_le hg0 hg1 hx0 hx1 hy0 hy1 hM1 hM2
    have e : (g * (1 / N₂) + 1 / N₁ - 1 / N₂ * (1 / N₁)) *
        (g * (1 / N₁) + 1 / N₂ - 1 / N₂ * (1 / N₁)) =
        g ^ 2 * ((N₁ + u) * (N₂ + v) / (N₁ ^ 2 * N₂ ^ 2)) := by
      simp only [hN₁, hN₂]; field_simp; ring
    rw [e] at this
    exact le_of_mul_le_mul_left this (by positivity)
  have hlogpriv : Real.log (N₁ + u) + Real.log (N₂ + v) - 2 * Real.log N₁ - 2 * Real.log N₂ ≤
      Real.log M := by
    have h := Real.log_le_log (by positivity) hpriv
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have e1 : 1 + (c₁ + u + g * c₂) / N₁ = (1 + (c₁ + u + g * (c₂ + v))) / N₁ := by
    field_simp; simp only [hN₁]; ring
  have e2 : 1 + v / N₂ = (N₂ + v) / N₂ := by field_simp
  have e3 : 1 + u / N₁ = (N₁ + u) / N₁ := by field_simp
  have e4 : 1 + (c₂ + v + g * c₁) / N₂ = (1 + (c₂ + v + g * (c₁ + u))) / N₂ := by
    field_simp; simp only [hN₂]; ring
  have hQ₁ : 0 < 1 + (c₁ + u + g * (c₂ + v)) := by positivity
  have hQ₂ : 0 < 1 + (c₂ + v + g * (c₁ + u)) := by positivity
  unfold cap log2
  rw [e1, e2, e3, e4, div_one, div_one, Real.log_div hQ₁.ne' hN₁p.ne',
    Real.log_div (by positivity) hN₂p.ne', Real.log_div (by positivity) hN₁p.ne',
    Real.log_div hQ₂.ne' hN₂p.ne']
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : (1 / 2 : ℝ) * ((Real.log (1 + (c₁ + u + g * (c₂ + v))) - Real.log N₁) / Real.log 2) +
      1 / 2 * ((Real.log (N₂ + v) - Real.log N₂) / Real.log 2) +
      (1 / 2 * ((Real.log (N₁ + u) - Real.log N₁) / Real.log 2) +
        1 / 2 * ((Real.log (1 + (c₂ + v + g * (c₁ + u))) - Real.log N₂) / Real.log 2)) -
      (1 / 2 * (Real.log (1 + (c₁ + u + g * (c₂ + v))) / Real.log 2) +
        1 / 2 * (Real.log (1 + (c₂ + v + g * (c₁ + u))) / Real.log 2) +
        Real.log M / Real.log 2 / 2) =
      (Real.log (N₁ + u) + Real.log (N₂ + v) - 2 * Real.log N₁ - 2 * Real.log N₂ -
        Real.log M) / (2 * Real.log 2) := by
    field_simp; ring
  have hneg : (Real.log (N₁ + u) + Real.log (N₂ + v) - 2 * Real.log N₁ - 2 * Real.log N₂ -
      Real.log M) / (2 * Real.log 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

private lemma wsum_lin {m : ℕ} (w x y : Fin m → ℝ) (c : ℝ) :
    ∑ i, w i * (x i + c * y i) = ∑ i, w i * x i + c * ∑ i, w i * y i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma wsum_add_const {m : ℕ} (w x y : Fin m → ℝ) (c : ℝ) (hw1 : ∑ i, w i = 1) :
    ∑ i, w i * (x i + y i + c) = ∑ i, w i * x i + ∑ i, w i * y i + c := by
  have : ∑ i, w i * (x i + y i + c) = ∑ i, w i * x i + ∑ i, w i * y i + c * ∑ i, w i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, hw1, mul_one]

/-- **Upper bound on the sum rate of the frozen Gaussian HK region (symmetric weak gain, any
    powers).**  For `g = a² ∈ (0,1)` and every `M ≥ max(1/g, K²)`, `K = (1+g)²/(4g)`, every
    point of `InGaussianHKRegion a a P₁ P₂` satisfies
    `2 (R₁ + R₂) ≤ C(P₁ + g P₂) + C(P₂ + g P₁) + ½ log₂ M`, `C(s) = ½ log₂(1 + s)`. -/
theorem sum_rate_le {a P₁ P₂ R₁ R₂ M : ℝ} (hg0 : 0 < a ^ 2) (hg1 : a ^ 2 < 1)
    (hM1 : 1 / a ^ 2 ≤ M) (hM2 : ((1 + a ^ 2) ^ 2 / (4 * a ^ 2)) ^ 2 ≤ M)
    (h : InGaussianHKRegion a a P₁ P₂ R₁ R₂) :
    2 * (R₁ + R₂) ≤ cap (P₁ + a ^ 2 * P₂) + cap (P₂ + a ^ 2 * P₁) + log2 M / 2 := by
  obtain ⟨-, -, m, w, P₁c, P₁p, P₂c, P₂p, hw, hw1, hnn, hP₁, hP₂, h⟩ := h
  dsimp only at h
  obtain ⟨-, -, h3, h4, -⟩ := h
  set Q₁ : Fin m → ℝ := fun i => P₁c i + P₁p i + a ^ 2 * (P₂c i + P₂p i) with hQ₁
  set Q₂ : Fin m → ℝ := fun i => P₂c i + P₂p i + a ^ 2 * (P₁c i + P₁p i) with hQ₂
  have hph : ∀ i,
      (cap ((P₁c i + P₁p i + a ^ 2 * P₂c i) / (1 + a ^ 2 * P₂p i)) +
        cap (P₂p i / (1 + a ^ 2 * P₁p i))) +
      (cap (P₁p i / (1 + a ^ 2 * P₂p i)) +
        cap ((P₂c i + P₂p i + a ^ 2 * P₁c i) / (1 + a ^ 2 * P₁p i))) ≤
      cap (Q₁ i / 1) + cap (Q₂ i / 1) + log2 M / 2 := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := hnn i
    exact phase_rows_le hg0 hg1 h1 h2 h3 h4 hM1 hM2
  have hsum : ∑ i, w i * ((cap ((P₁c i + P₁p i + a ^ 2 * P₂c i) / (1 + a ^ 2 * P₂p i)) +
        cap (P₂p i / (1 + a ^ 2 * P₁p i))) +
      (cap (P₁p i / (1 + a ^ 2 * P₂p i)) +
        cap ((P₂c i + P₂p i + a ^ 2 * P₁c i) / (1 + a ^ 2 * P₁p i)))) ≤
      ∑ i, w i * (cap (Q₁ i / 1) + cap (Q₂ i / 1) + log2 M / 2) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hph i) (hw i)
  rw [wsum_add_const w _ _ _ hw1] at hsum
  simp only [mul_add, Finset.sum_add_distrib] at hsum h3 h4
  have hQ₁nn : ∀ i, 0 ≤ Q₁ i := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := hnn i; simp only [hQ₁]; positivity
  have hQ₂nn : ∀ i, 0 ≤ Q₂ i := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := hnn i; simp only [hQ₂]; positivity
  have J₁ := avg_cap_le (w := w) (x := Q₁) (N := fun _ => 1) (P := P₁ + a ^ 2 * P₂) hw hw1
    hQ₁nn (fun _ => le_rfl) (by
      simp only [hQ₁]
      rw [wsum_lin]
      nlinarith [mul_le_mul_of_nonneg_left hP₂ hg0.le])
  have J₂ := avg_cap_le (w := w) (x := Q₂) (N := fun _ => 1) (P := P₂ + a ^ 2 * P₁) hw hw1
    hQ₂nn (fun _ => le_rfl) (by
      simp only [hQ₂]
      rw [wsum_lin]
      nlinarith [mul_le_mul_of_nonneg_left hP₁ hg0.le])
  unfold cap at hsum J₁ J₂ ⊢
  linarith

/-! ### Attainment on the branch `g ≤ g*` at large power -/

private lemma l2_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log2 (x * y) = log2 x + log2 y := by
  unfold log2; rw [Real.log_mul hx.ne' hy.ne', add_div]

private lemma l2_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log2 (x / y) = log2 x - log2 y := by
  unfold log2; rw [Real.log_div hx.ne' hy.ne', sub_div]

private lemma l2_le {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : log2 x ≤ log2 y := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_pos one_lt_two).le

private lemma l2_nonneg {x : ℝ} (h : 1 ≤ x) : 0 ≤ log2 x := by
  have := l2_le one_pos h
  simpa [log2] using this

/-- `cap (X / N) = ½ (log₂ Y - log₂ N)` whenever `N + X = Y`. -/
private lemma cap_ratio {X N Y : ℝ} (hN : 0 < N) (hY : 0 < Y) (h : N + X = Y) :
    cap (X / N) = (log2 Y - log2 N) / 2 := by
  have : 1 + X / N = Y / N := by rw [← h]; field_simp
  unfold cap; rw [this, l2_div hY hN]; ring

/-- The symmetric-branch value `½ log₂(1 + (1+g)P) + ½ log₂ K`, `K = (1+g)²/(4g)`. -/
noncomputable def sumRateK (g P : ℝ) : ℝ := cap (P + g * P) + log2 ((1 + g) ^ 2 / (4 * g)) / 2

/-- **Attainment.**  For `g = a² ∈ (0,1)` and `P ≥ (1 - g³)/(g³(1+g))`, the equal-rate point with
    sum rate `½ log₂(1 + (1+g)P) + ½ log₂ K` is in the frozen region (single phase, private
    power `s* = (1-g)/(g(1+g))` for both users, rest common). -/
theorem sum_rate_attained {a P : ℝ} (hg0 : 0 < a ^ 2) (hg1 : a ^ 2 < 1)
    (hP : (1 - (a ^ 2) ^ 3) / ((a ^ 2) ^ 3 * (1 + a ^ 2)) ≤ P) :
    InGaussianHKRegion a a P P (sumRateK (a ^ 2) P / 2) (sumRateK (a ^ 2) P / 2) := by
  set g := a ^ 2 with hg
  set s : ℝ := (1 - g) / (g * (1 + g)) with hs
  set N : ℝ := 1 + g * s with hN
  set K : ℝ := (1 + g) ^ 2 / (4 * g) with hK
  have hs0 : 0 ≤ s := by positivity
  have hNp : 0 < N := by positivity
  have hKp : 0 < K := by positivity
  have hK1 : 1 ≤ K := by rw [hK, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (1 - g)]
  -- `N + s = K N²` (Gaussian private value) and `P ≥ s`
  have hNs : N + s = K * N ^ 2 := by simp only [hN, hs, hK]; field_simp; ring
  have hsP : s ≤ P := by
    refine le_trans ?_ hP
    rw [hs, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ g ^ 2 * (1 - g ^ 2) * (g * (1 + g)) := by
      have : 0 ≤ 1 - g ^ 2 := by nlinarith
      positivity
    nlinarith
  -- the key polynomial inequality `(1 + (1+g)P) K N² ≤ (1 + s + gP)²`
  set P₀ : ℝ := (1 - g ^ 3) / (g ^ 3 * (1 + g)) with hP₀
  have hfac : g * (1 + s + g * P) ^ 2 - (1 + (1 + g) * P) = g ^ 3 * (P - s) * (P - P₀) := by
    simp only [hs, hP₀]; field_simp; ring
  have hKN : K * N ^ 2 = 1 / g := by
    rw [← hNs]; simp only [hN, hs]; field_simp; ring
  have hpoly : (1 + (P + g * P)) * (K * N ^ 2) ≤ (1 + s + g * P) ^ 2 := by
    rw [hKN]
    have h1 : 0 ≤ g ^ 3 * (P - s) * (P - P₀) := by
      have : 0 ≤ P - s := by linarith
      have : 0 ≤ P - P₀ := by linarith
      positivity
    rw [mul_one_div, div_le_iff₀ hg0]
    nlinarith
  -- logarithmic facts
  have hA : 0 < 1 + (P + g * P) := by nlinarith
  have hB : 0 < 1 + s + g * P := by nlinarith
  have F1 : log2 (N + s) = log2 K + 2 * log2 N := by
    rw [hNs, l2_mul hKp (by positivity), pow_two, l2_mul hNp hNp]; ring
  have F2 : log2 (1 + (P + g * P)) + log2 K + 2 * log2 N ≤ 2 * log2 (1 + s + g * P) := by
    have := l2_le (by positivity) hpoly
    rw [l2_mul hA (by positivity), l2_mul hKp (by positivity), pow_two, l2_mul hNp hNp,
      pow_two, l2_mul hB hB] at this
    linarith
  have F3 : log2 (1 + s + g * P) ≤ log2 (N + P) :=
    l2_le hB (by simp only [hN]; nlinarith)
  have FK : 0 ≤ log2 K := l2_nonneg hK1
  have FA : 0 ≤ log2 (1 + (P + g * P)) := l2_nonneg (by nlinarith)
  -- the four distinct cap terms
  have cI : cap ((P - s + s) / (1 + a ^ 2 * s)) = (log2 (N + P) - log2 N) / 2 :=
    cap_ratio hNp (by linarith) (by simp only [hN, hg]; ring)
  have cF : cap ((P - s + s + a ^ 2 * (P - s)) / (1 + a ^ 2 * s)) =
      (log2 (1 + (P + g * P)) - log2 N) / 2 :=
    cap_ratio hNp hA (by simp only [hg]; ring)
  have cS : cap (s / (1 + a ^ 2 * s)) = (log2 (N + s) - log2 N) / 2 :=
    cap_ratio hNp (by linarith) (by simp only [hN, hg])
  have cX : cap ((s + a ^ 2 * (P - s)) / (1 + a ^ 2 * s)) =
      (log2 (1 + s + g * P) - log2 N) / 2 :=
    cap_ratio hNp hB (by simp only [hg]; ring)
  have hU : sumRateK g P = log2 (1 + (P + g * P)) / 2 + log2 K / 2 := by
    unfold sumRateK cap; ring
  have hU0 : 0 ≤ sumRateK g P := by rw [hU]; positivity
  apply basic_mem_region
  refine ⟨by linarith, by linarith, P - s, s, P - s, s, by linarith, hs0, by linarith,
    by linarith, hs0, by linarith, ?_⟩
  dsimp only
  unfold cap at cI cF cS cX
  rw [cI, cF, cS, cX, hU]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- On the branch `g³ + 5g² + 11g ≤ 1` (`g ≤ g* ≈ 0.0874`) we have `K² ≥ 1/g`. -/
theorem K_sq_ge {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hbr : g ^ 3 + 5 * g ^ 2 + 11 * g ≤ 1) :
    1 / g ≤ ((1 + g) ^ 2 / (4 * g)) ^ 2 := by
  rw [div_pow, div_le_div_iff₀ hg0 (by positivity)]
  have : (1 + g) ^ 4 - 16 * g = (1 - g) * (1 - (g ^ 3 + 5 * g ^ 2 + 11 * g)) := by ring
  have h2 : 0 ≤ (1 - g) * (1 - (g ^ 3 + 5 * g ^ 2 + 11 * g)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hg0.le h2]

/-- **Exact sum rate of the frozen Gaussian HK region, symmetric weak channel, `g ≤ g*`.**
    If `g = a² ∈ (0,1)` satisfies `g³ + 5g² + 11g ≤ 1` and `P ≥ (1 - g³)/(g³(1+g))`, then the
    largest sum rate `R₁ + R₂` over `InGaussianHKRegion a a P P` is exactly
    `½ log₂(1 + (1+g)P) + ½ log₂((1+g)²/(4g))`. -/
theorem sum_rate_isGreatest {a P : ℝ} (hg0 : 0 < a ^ 2) (hg1 : a ^ 2 < 1)
    (hbr : (a ^ 2) ^ 3 + 5 * (a ^ 2) ^ 2 + 11 * a ^ 2 ≤ 1)
    (hP : (1 - (a ^ 2) ^ 3) / ((a ^ 2) ^ 3 * (1 + a ^ 2)) ≤ P) :
    IsGreatest {r : ℝ | ∃ R₁ R₂, InGaussianHKRegion a a P P R₁ R₂ ∧ r = R₁ + R₂}
      (sumRateK (a ^ 2) P) := by
  refine ⟨⟨_, _, sum_rate_attained hg0 hg1 hP, by ring⟩, ?_⟩
  rintro r ⟨R₁, R₂, h, rfl⟩
  have hle := sum_rate_le hg0 hg1 (K_sq_ge hg0 hg1 hbr) le_rfl h
  have hKp : 0 < (1 + a ^ 2) ^ 2 / (4 * a ^ 2) := by positivity
  rw [pow_two ((1 + a ^ 2) ^ 2 / (4 * a ^ 2)), l2_mul hKp hKp] at hle
  unfold sumRateK
  linarith

end InfoTheory.PaperProofs.GaussianICSymmetricHKSumRate

/-! Axiom guard: only the standard axioms. -/
run_cmd do
  for decl in [``InfoTheory.PaperProofs.GaussianICSymmetricHKSumRate.private_factor_le,
      ``InfoTheory.PaperProofs.GaussianICSymmetricHKSumRate.phase_rows_le,
      ``InfoTheory.PaperProofs.GaussianICSymmetricHKSumRate.sum_rate_le,
      ``InfoTheory.PaperProofs.GaussianICSymmetricHKSumRate.sum_rate_attained,
      ``InfoTheory.PaperProofs.GaussianICSymmetricHKSumRate.K_sq_ge,
      ``InfoTheory.PaperProofs.GaussianICSymmetricHKSumRate.sum_rate_isGreatest] do
    let axs ← Lean.collectAxioms decl
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on nonstandard axioms: {extra}"
