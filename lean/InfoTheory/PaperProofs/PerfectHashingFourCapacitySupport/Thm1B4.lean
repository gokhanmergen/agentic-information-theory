import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.CouplingB4
import InfoTheory.Known.Certificates.PerfectHashingFourCapacity

/-!
# Theorem 1 at `b = 4`: `R₄ ≤ 9 log₂ 3 / (8 (3 log₂ 3 + 1)) < 0.309838 < 6/19`

The proof is the paper's: couple on the prefix of length `m = ⌊w* n⌋` with
`w* = 9 / (4 (3 log₂ 3 + 1))`, use Lemma 2 with `η = ε/8` to make `Pr[X = Y] → 0`
whenever the rate exceeds `R^cc + ε`, and compare with the Hansel/Lemma 4 bound
`(5/24) m + (3/8)(n - m) ≤ R^cc n + 1/6`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity
open InfoTheory.Solutions.PerfectHashingFourCapacity

namespace InfoTheory.PaperProofs.PerfectHashingFourCapacity

/-! ### Rational bounds on `log₂ x` from integer power comparisons -/

lemma log2_lt_of_pow_lt {x : ℝ} (hx : 0 < x) {p q : ℕ} (hq : 0 < q)
    (h : x ^ q < (2 : ℝ) ^ p) : log2 x < (p : ℝ) / q := by
  unfold log2
  have hl2 := Real.log_pos one_lt_two
  have h1 := Real.log_lt_log (pow_pos hx q) h
  rw [Real.log_pow, Real.log_pow] at h1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_lt_div_iff₀ hl2 hqR]
  linarith

lemma lt_log2_of_lt_pow {x : ℝ} {p q : ℕ} (hq : 0 < q)
    (h : (2 : ℝ) ^ p < x ^ q) : (p : ℝ) / q < log2 x := by
  unfold log2
  have hl2 := Real.log_pos one_lt_two
  have h1 := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_lt_div_iff₀ hqR hl2]
  linarith

/-- Natural-number form: `x^q < 2^p` gives `log₂ x < p/q`. -/
lemma log2_lt_of_nat_pow_lt {x p q : ℕ} (hx : 0 < x) (hq : 0 < q) (h : x ^ q < 2 ^ p) :
    log2 (x : ℝ) < (p : ℝ) / q := by
  unfold log2
  have hl2 := Real.log_pos one_lt_two
  have hxR : (0:ℝ) < x := by exact_mod_cast hx
  have h' : ((x ^ q : ℕ) : ℝ) < ((2 ^ p : ℕ) : ℝ) := Nat.cast_lt.mpr h
  have h1 := Real.log_lt_log (by positivity) h'
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at h1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_lt_div_iff₀ hl2 hqR]
  push_cast at h1
  linarith

/-- Natural-number form: `2^p < x^q` gives `p/q < log₂ x`. -/
lemma lt_log2_of_nat_lt_pow {x p q : ℕ} (hq : 0 < q) (h : 2 ^ p < x ^ q) :
    (p : ℝ) / q < log2 (x : ℝ) := by
  unfold log2
  have hl2 := Real.log_pos one_lt_two
  have h' : ((2 ^ p : ℕ) : ℝ) < ((x ^ q : ℕ) : ℝ) := Nat.cast_lt.mpr h
  have h1 := Real.log_lt_log (by positivity) h'
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at h1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_lt_div_iff₀ hqR hl2]
  push_cast at h1
  linarith

theorem three_pow_lt_two_pow : (3 : ℕ) ^ 15601 < 2 ^ 24727 := by decide +kernel

/-- `log₂ 3 < 24727/15601` (a continued-fraction convergent), from `3^15601 < 2^24727`. -/
lemma log2_three_lt : log2 3 < (24727 : ℝ) / 15601 := by
  have := log2_lt_of_nat_pow_lt (x := 3) (p := 24727) (q := 15601) (by norm_num) (by norm_num)
    three_pow_lt_two_pow
  simpa only [Nat.cast_ofNat] using this

lemma three_halves_lt_log2_three : (3 : ℝ) / 2 < log2 3 := by
  have := lt_log2_of_lt_pow (x := 3) (p := 3) (q := 2) (by norm_num) (by norm_num)
  exact_mod_cast this

lemma log2_three_lt_two : log2 3 < 2 := by
  have := log2_three_lt; linarith

/-! ### The closed form and the balancing prefix fraction at `b = 4` -/

/-- `R^cc_{(4,4)} = 9 log₂ 3 / (8 (3 log₂ 3 + 1))`. -/
noncomputable def rcc4 : ℝ := 9 * log2 3 / (8 * (3 * log2 3 + 1))

/-- `w* = 9 / (4 (3 log₂ 3 + 1))` (eq. (w*) at `b = 4`, using `log₂ 2 = 1`). -/
noncomputable def wstar4 : ℝ := 9 / (4 * (3 * log2 3 + 1))

lemma wstar4_pos : 0 < wstar4 := by
  have := three_halves_lt_log2_three
  unfold wstar4; positivity

lemma wstar4_lt_one : wstar4 < 1 := by
  have := three_halves_lt_log2_three
  unfold wstar4
  rw [div_lt_one (by positivity)]
  linarith

lemma rcc4_eq_capacity : rcc4 = wstar4 * log2 3 / 2 := by
  have := three_halves_lt_log2_three
  unfold rcc4 wstar4
  have h : (3 * log2 3 + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- The balance equation (balance_eq) at `b = 4`. -/
lemma rcc4_eq_hansel : rcc4 = 3 / 8 - wstar4 / 6 := by
  have := three_halves_lt_log2_three
  unfold rcc4 wstar4
  have h : (3 * log2 3 + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma rcc4_nonneg : 0 ≤ rcc4 := by
  have := three_halves_lt_log2_three
  unfold rcc4; positivity

lemma rcc4_le_one : rcc4 ≤ 1 := by
  rw [rcc4_eq_hansel]; linarith [wstar4_pos]

/-- **Numerical part of Theorem 1 (`b = 4`).** `9 log₂ 3 / (8 (3 log₂ 3 + 1)) < 0.309838 < 6/19`. -/
theorem rcc4_lt : rcc4 < (309838 : ℝ) / 1000000 ∧ (309838 : ℝ) / 1000000 < 6 / 19 := by
  refine ⟨?_, by norm_num⟩
  have h1 := log2_three_lt
  have h2 := three_halves_lt_log2_three
  unfold rcc4
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-! ### The eventual rate bound -/

/-- The exponentially small collision term: if `m ≤ w* n` and `log M > (R^cc + ε) n log 2`
then `3^{(1/2 + ε/4) m} / M ≤ exp(-(ε/2) n log 2)`. -/
lemma collision_term2 {n m : ℕ} {ε M : ℝ} (hε : 0 < ε) (hM0 : 0 < M)
    (hm_le : (m : ℝ) ≤ wstar4 * n)
    (hlogM : (rcc4 + ε) * n * Real.log 2 < Real.log M) :
    (3 : ℝ) ^ ((1 / 2 + 2 * (ε / 8)) * m) / M ≤ Real.exp (-(ε / 2) * n * Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hlog3 : Real.log 3 = log2 3 * Real.log 2 := by unfold log2; field_simp
  have hwL : wstar4 * log2 3 = 2 * rcc4 := by rw [rcc4_eq_capacity]; ring
  have hA : Real.log 3 * ((1 / 2 + 2 * (ε / 8)) * m) ≤
      Real.log 3 * ((1 / 2 + 2 * (ε / 8)) * (wstar4 * n)) := by
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have : 0 ≤ 1 / 2 + 2 * (ε / 8) := by positivity
    gcongr
  have hB : Real.log 3 * ((1 / 2 + 2 * (ε / 8)) * (wstar4 * n)) =
      (1 + ε / 2) * rcc4 * n * Real.log 2 := by
    rw [hlog3]
    calc log2 3 * Real.log 2 * ((1 / 2 + 2 * (ε / 8)) * (wstar4 * n))
        = (1 / 2 + 2 * (ε / 8)) * (wstar4 * log2 3) * n * Real.log 2 := by ring
      _ = (1 + ε / 2) * rcc4 * n * Real.log 2 := by rw [hwL]; ring
  have hD : (ε / 2) * rcc4 * n * Real.log 2 ≤ (ε / 2) * n * Real.log 2 := by
    have h1 := rcc4_le_one
    have hnl : 0 ≤ (ε / 2) * (n * Real.log 2) := by positivity
    have : (ε / 2) * rcc4 * n * Real.log 2 = rcc4 * ((ε / 2) * (n * Real.log 2)) := by ring
    rw [this]
    have : (ε / 2) * n * Real.log 2 = 1 * ((ε / 2) * (n * Real.log 2)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 hnl
  have hexpo : Real.log 3 * ((1 / 2 + 2 * (ε / 8)) * m) ≤
      -(ε / 2) * n * Real.log 2 + Real.log M := by
    have : (rcc4 + ε) * n * Real.log 2 = rcc4 * n * Real.log 2 + ε * n * Real.log 2 := by ring
    have : (1 + ε / 2) * rcc4 * n * Real.log 2 =
        rcc4 * n * Real.log 2 + (ε / 2) * rcc4 * n * Real.log 2 := by ring
    linarith
  rw [div_le_iff₀ hM0]
  calc Real.exp (Real.log 3 * ((1 / 2 + 2 * (ε / 8)) * m))
      ≤ Real.exp (-(ε / 2) * n * Real.log 2 + Real.log M) := Real.exp_le_exp.2 hexpo
    _ = Real.exp (-(ε / 2) * n * Real.log 2) * M := by rw [Real.exp_add, Real.exp_log hM0]

/-- `exp(-(ε/2) n log 2) ≤ ε/8` once `ε n log 2 ≥ 32/ε`. -/
lemma exp_small {ε x : ℝ} (hε : 0 < ε) (hx : 32 / ε ≤ ε * x * Real.log 2) :
    Real.exp (-(ε / 2) * x * Real.log 2) ≤ ε / 8 := by
  have hlb := Real.add_one_le_exp ((ε / 2) * x * Real.log 2)
  have h16 : 16 / ε ≤ (ε / 2) * x * Real.log 2 := by
    have h1 : (ε / 2) * x * Real.log 2 = (ε * x * Real.log 2) / 2 := by ring
    have h2 : 32 / ε = 2 * (16 / ε) := by ring
    rw [h1]; linarith
  have h816 : 8 / ε ≤ 16 / ε := by gcongr; norm_num
  have hpos : 0 < (ε / 2) * x * Real.log 2 := by
    have : 0 < 16 / ε := by positivity
    linarith
  rw [show -(ε / 2) * x * Real.log 2 = -((ε / 2) * x * Real.log 2) by ring, Real.exp_neg,
    inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  have : (ε / 8)⁻¹ = 8 / ε := by field_simp
  rw [this]; linarith

/-- The final real-arithmetic step of Theorem 1: from the Hansel bound with collision
probability `ξ ≤ ε/4`, `2/M ≤ ε/8`, `M ≥ 4` and `log₂ M ≤ 2n` one gets
`log₂ M ≤ (R + 3ε/4) n + 7/6`. -/
lemma rate_arith {M ξ ε n R : ℝ} (hM4 : 4 < M) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ ε / 4)
    (h2M : 2 / M ≤ ε / 8) (hε1 : ε ≤ 1) (_hn : 0 ≤ n) (hLg_le : log2 M ≤ 2 * n)
    (hLg_nn : 0 ≤ log2 M)
    (hhan : (1 - ξ) * ((M - 2) / M) * log2 (M - 2) ≤ R * n + 1 / 6) :
    log2 M ≤ (R + 3 * ε / 4) * n + 7 / 6 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM0 : 0 < M := by linarith
  have hlogM2_lb : log2 M - 1 ≤ log2 (M - 2) := by
    have hhalf : M / 2 ≤ M - 2 := by linarith
    have hdiv : log2 (M / 2) = log2 M - 1 := by
      unfold log2
      rw [Real.log_div hM0.ne' (by norm_num), sub_div, div_self hl2.ne']
    rw [← hdiv]
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hhalf) hl2.le
  have hlogM2_nn : 0 ≤ log2 (M - 2) := by
    unfold log2; exact div_nonneg (Real.log_nonneg (by linarith)) hl2.le
  have hfac : 1 - ξ - 2 / M ≤ (1 - ξ) * ((M - 2) / M) := by
    have : (M - 2) / M = 1 - 2 / M := by field_simp
    rw [this]
    have : 0 ≤ ξ * (2 / M) := by positivity
    nlinarith
  have hfac_nn : 0 ≤ 1 - ξ - 2 / M := by linarith
  have step1 : (1 - ξ - 2 / M) * log2 (M - 2) ≤ (1 - ξ) * ((M - 2) / M) * log2 (M - 2) :=
    mul_le_mul_of_nonneg_right hfac hlogM2_nn
  have step2 : (1 - ξ - 2 / M) * (log2 M - 1) ≤ (1 - ξ - 2 / M) * log2 (M - 2) :=
    mul_le_mul_of_nonneg_left hlogM2_lb hfac_nn
  have h1 : (ξ + 2 / M) * log2 M ≤ (3 * ε / 8) * (2 * n) := by
    apply mul_le_mul (by linarith) hLg_le hLg_nn (by linarith)
  have h2 : 0 ≤ ξ + 2 / M := by positivity
  have step3 : log2 M - 1 - (3 * ε / 4) * n ≤ (1 - ξ - 2 / M) * (log2 M - 1) := by
    nlinarith
  nlinarith

set_option maxHeartbeats 800000 in
/-- For every `ε ∈ (0, 1]`, `R^cc + ε` is an eventual upper bound on the rate of 4-hash codes. -/
lemma theorem1_b4_eventual {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ C : Finset (Fin n → Fin 4), C.Nonempty →
      IsFourHashCode n C → log2 (C.card : ℝ) / (n : ℝ) ≤ rcc4 + ε := by
  classical
  have hw0 : 0 < wstar4 := wstar4_pos
  have hw1 : wstar4 < 1 := wstar4_lt_one
  have hη0 : (0 : ℝ) < ε / 8 := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm_tend : Filter.Tendsto (fun n : ℕ => ⌊wstar4 * (n : ℝ)⌋₊) Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp
      (Filter.Tendsto.const_mul_atTop hw0 tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ⌈3 / (2 * (ε / 8) ^ 2 * ε)⌉₊ + 1 ≤ ⌊wstar4 * (n : ℝ)⌋₊ ∧
        32 / (ε ^ 2 * Real.log 2) + 14 / ε + 1 ≤ (n : ℝ) :=
    (hm_tend.eventually_ge_atTop _).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N + 1, Nat.succ_pos _, fun n hn C hne hC => ?_⟩
  obtain ⟨hmK, hnT⟩ := hN n (by omega)
  by_contra hgt
  push Not at hgt
  have h32 : 0 ≤ 32 / (ε ^ 2 * Real.log 2) := by positivity
  have h14 : 0 ≤ 14 / ε := by positivity
  have hnR : (0 : ℝ) < n := by linarith
  have hM0 : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hLg_gt : (rcc4 + ε) * n < log2 (C.card : ℝ) := (lt_div_iff₀ hnR).1 hgt
  have hlogM : Real.log (C.card : ℝ) = log2 (C.card : ℝ) * Real.log 2 := by
    unfold log2; field_simp
  have hrc := rcc4_nonneg
  have hεn_lt : ε * n < log2 (C.card : ℝ) := by
    have := mul_nonneg hrc hnR.le
    linarith
  have hMexp : Real.exp (ε * n * Real.log 2) < (C.card : ℝ) := by
    have h1 : ε * n * Real.log 2 < Real.log (C.card : ℝ) := by
      rw [hlogM]; exact mul_lt_mul_of_pos_right hεn_lt hl2
    calc Real.exp (ε * n * Real.log 2) < Real.exp (Real.log (C.card : ℝ)) := Real.exp_lt_exp.2 h1
      _ = (C.card : ℝ) := Real.exp_log hM0
  have hexp_lb := Real.add_one_le_exp (ε * n * Real.log 2)
  have hεnl : 32 / ε ≤ ε * n * Real.log 2 := by
    have h : 32 / (ε ^ 2 * Real.log 2) ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ hε]
    have : ε * (ε * n * Real.log 2) = n * (ε ^ 2 * Real.log 2) := by ring
    linarith
  have hM16 : 16 / ε < (C.card : ℝ) := by
    have : 16 / ε ≤ 32 / ε := by gcongr; norm_num
    linarith
  have hM4 : (4 : ℝ) < C.card := by
    have : 16 ≤ 16 / ε := by rw [le_div_iff₀ hε]; linarith
    linarith
  have hcard3 : 3 ≤ C.card := by
    have h3 : (3 : ℝ) ≤ (C.card : ℝ) := by linarith
    exact_mod_cast h3
  -- the prefix length
  have hm_le : ((⌊wstar4 * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ wstar4 * n := Nat.floor_le (by positivity)
  have hm_gt : wstar4 * n - 1 < ((⌊wstar4 * (n : ℝ)⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (wstar4 * (n : ℝ)); linarith
  have hmn : ⌊wstar4 * (n : ℝ)⌋₊ ≤ n := by
    have : ((⌊wstar4 * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ n := by
      have := mul_le_mul_of_nonneg_right hw1.le hnR.le
      linarith
    exact_mod_cast this
  have hm_pos : 0 < ⌊wstar4 * (n : ℝ)⌋₊ := by omega
  -- collision bound
  have hcoll := lemma2_collision hmn hm_pos hne hη0 (by linarith)
  have hterm1 : 3 / (16 * (ε / 8) ^ 2 * (⌊wstar4 * (n : ℝ)⌋₊ : ℕ)) ≤ ε / 8 := by
    have hKm : (3 / (2 * (ε / 8) ^ 2 * ε) : ℝ) ≤ ((⌊wstar4 * (n : ℝ)⌋₊ : ℕ) : ℝ) := by
      have h1 := Nat.le_ceil (3 / (2 * (ε / 8) ^ 2 * ε))
      have h2 : ((⌈3 / (2 * (ε / 8) ^ 2 * ε)⌉₊ : ℕ) : ℝ) ≤ ((⌊wstar4 * (n : ℝ)⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ⌈3 / (2 * (ε / 8) ^ 2 * ε)⌉₊ ≤ ⌊wstar4 * (n : ℝ)⌋₊)
      linarith
    have hmR : (0 : ℝ) < ((⌊wstar4 * (n : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hm_pos
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hKm
    have : ε / 8 * (16 * (ε / 8) ^ 2 * ((⌊wstar4 * (n : ℝ)⌋₊ : ℕ) : ℝ)) =
        ((⌊wstar4 * (n : ℝ)⌋₊ : ℕ) : ℝ) * (2 * (ε / 8) ^ 2 * ε) := by ring
    linarith
  have hterm2 := (collision_term2 (m := ⌊wstar4 * (n : ℝ)⌋₊) hε hM0 hm_le
    (by rw [hlogM]; exact mul_lt_mul_of_pos_right hLg_gt hl2)).trans (exp_small hε hεnl)
  have hξ0 : 0 ≤ ∑ x ∈ C, pXY hmn C x x := Finset.sum_nonneg fun x _ => pXY_nonneg hmn hne x x
  -- Hansel + Lemma 4
  have hhan := hansel_channel_bound hmn hC hcard3
  have hrhs : (5 / 24 : ℝ) * (⌊wstar4 * (n : ℝ)⌋₊ : ℕ) +
      (3 / 8 : ℝ) * ((n : ℝ) - ((⌊wstar4 * (n : ℝ)⌋₊ : ℕ) : ℝ)) ≤ rcc4 * n + 1 / 6 := by
    rw [rcc4_eq_hansel]; linarith
  have hcard_le : (C.card : ℝ) ≤ (4 : ℝ) ^ n := by
    have h := Finset.card_le_univ C
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ] at h
    exact_mod_cast h
  have hLg_le : log2 (C.card : ℝ) ≤ 2 * n := by
    have h1 : log2 (C.card : ℝ) ≤ log2 ((4 : ℝ) ^ n) := by
      unfold log2; gcongr
    have h2 : log2 ((4 : ℝ) ^ n) = 2 * n := by
      unfold log2
      rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      field_simp; push_cast; ring
    linarith
  have h2M : 2 / (C.card : ℝ) ≤ ε / 8 := by
    rw [div_le_iff₀ hM0]
    have := (div_lt_iff₀ hε).1 hM16
    linarith
  have hεn0 : 0 < ε * n := mul_pos hε hnR
  have hfin := rate_arith hM4 hξ0 (by linarith) h2M hε1 hnR.le hLg_le (by linarith)
    (hhan.trans hrhs)
  have hεn : 14 ≤ ε * n := by
    have : 14 / ε ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  linarith

/-- **Theorem 1 at `b = 4`.** `R₄ ≤ 9 log₂ 3 / (8 (3 log₂ 3 + 1))`. -/
theorem theorem1_b4 : fourHashRate ≤ rcc4 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨N, hN, h⟩ := theorem1_b4_eventual hε' (min_le_right _ _)
  have hmem : rcc4 + min ε 1 ∈ InfoTheory.Known.Certificates.PerfectHashingFourCapacity.capSet :=
    ⟨N, hN, h⟩
  have := csInf_le InfoTheory.Known.Certificates.PerfectHashingFourCapacity.capSet_bddBelow hmem
  have hmin : min ε 1 ≤ ε := min_le_left _ _
  exact this.trans (by linarith)

/-- **Theorem 1 at `b = 4`, numerical form.** `R₄ ≤ 9 log₂ 3/(8(3 log₂ 3 + 1)) < 0.309838 < 6/19`. -/
theorem theorem1_b4_numeric :
    fourHashRate ≤ 9 * log2 3 / (8 * (3 * log2 3 + 1)) ∧
      9 * log2 3 / (8 * (3 * log2 3 + 1)) < (309838 : ℝ) / 1000000 ∧
      (309838 : ℝ) / 1000000 < 6 / 19 :=
  ⟨theorem1_b4, rcc4_lt.1, rcc4_lt.2⟩

end InfoTheory.PaperProofs.PerfectHashingFourCapacity
