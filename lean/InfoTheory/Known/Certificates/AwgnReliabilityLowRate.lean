import InfoTheory.Problems.AwgnReliabilityLowRate
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.AwgnReliabilityLowRate`

The frozen statement asks whether the reliability function of the power-constrained AWGN channel
(unit noise variance, SNR `P`, nats, `ℝ≥0∞`-valued) equals Gallager's expurgated exponent
`E_ex(R, P) = (P/4)(1 - √(1 - e^{-2R}))` for every `0 < R ≤ R_x(P) = ½ ln(½ + ½√(1 + P²/4))`.

## Certified (about exactly these objects)
* **Formula sanity.**  `awgnExpurgatedExponent_zero` : `E_ex(0, P) = P/4`, the known zero-rate
  reliability `E(0⁺, P) = P/4` of the AWGN channel (Shannon 1959), so the formula is normalized
  as stated (nats, unit noise, SNR `P`); `awgnExpurgatedExponent_pos` : `E_ex(R, P) > 0` for
  `P, R > 0`.
* **The rate range is a nonempty interval below capacity.**  `awgnExpurgatedRateLimit_pos` :
  `R_x(P) > 0`, and `awgnExpurgatedRateLimit_lt_capacity` : `R_x(P) < ½ ln(1 + P)`.
* **The minimum error probability is not a junk value.**  `awgnMinError_le_one` : for `P ≥ 0`
  and `M ≥ 1` a feasible code exists and `P_e*(n, M, P) ≤ 1` (so the `sInf` is not `⊤`).
* **Regression (reliability vanishes above capacity; passes).**  `awgnReliability_eq_zero_of_gt`
  : for `P ≥ 0` and `R > ½ ln(1 + P)`, `awgnReliability R P = 0`, from the finite-blocklength
  converse `Known.GaussianChannel.awgn_code_converse`.  This confirms the rate normalization
  (`M = ⌈e^{nR}⌉`, capacity `½ ln(1 + P)` nats) of the frozen reliability function.

## Not certified
* The lower bound `E(R, P) ≥ E_ex(R, P)` (Gallager 1968, §7.4: Gaussian-ensemble expurgation),
  the zero-rate value `E(0⁺, P) = P/4` itself, and finiteness of `awgnReliability` below
  capacity (needs an exponential lower bound on the error probability of every code).  None of
  these is in `Bridge`/`Known`.
-/

open scoped BigOperators ENNReal

namespace InfoTheory.Known.Certificates.AwgnReliabilityLowRate

open InfoTheory InfoTheory.Problems.AwgnReliabilityLowRate

/-! ### The expurgated exponent and its rate range -/

theorem awgnExpurgatedExponent_zero (P : ℝ) : awgnExpurgatedExponent 0 P = P / 4 := by
  simp [awgnExpurgatedExponent]

theorem awgnExpurgatedExponent_pos {P R : ℝ} (hP : 0 < P) (hR : 0 < R) :
    0 < awgnExpurgatedExponent R P := by
  unfold awgnExpurgatedExponent
  have he : Real.exp (-2 * R) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : Real.sqrt (1 - Real.exp (-2 * R)) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have := Real.exp_pos (-2 * R)
    linarith
  have : 0 < 1 - Real.sqrt (1 - Real.exp (-2 * R)) := by linarith
  positivity

theorem awgnExpurgatedRateLimit_pos {P : ℝ} (hP : 0 < P) : 0 < awgnExpurgatedRateLimit P := by
  unfold awgnExpurgatedRateLimit
  have hs : 1 < Real.sqrt (1 + P ^ 2 / 4) := by
    rw [Real.lt_sqrt zero_le_one]
    have : 0 < P ^ 2 / 4 := by positivity
    linarith
  have : 1 < 1 / 2 + (1 / 2 : ℝ) * Real.sqrt (1 + P ^ 2 / 4) := by linarith
  have := Real.log_pos this
  positivity

theorem awgnExpurgatedRateLimit_lt_capacity {P : ℝ} (hP : 0 < P) :
    awgnExpurgatedRateLimit P < (1 / 2 : ℝ) * Real.log (1 + P) := by
  unfold awgnExpurgatedRateLimit
  have hs : Real.sqrt (1 + P ^ 2 / 4) < 1 + 2 * P := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have h1 : 0 < 1 / 2 + (1 / 2 : ℝ) * Real.sqrt (1 + P ^ 2 / 4) := by
    have := Real.sqrt_nonneg (1 + P ^ 2 / 4); linarith
  have h2 : 1 / 2 + (1 / 2 : ℝ) * Real.sqrt (1 + P ^ 2 / 4) < 1 + P := by linarith
  have := Real.log_lt_log h1 h2
  linarith

/-! ### The minimum error probability is a genuine probability -/

/-- For `P ≥ 0` and `M ≥ 1`, the all-zero code with a constant decoder is feasible, and every
    feasible code has average error probability `≤ 1`; hence `P_e*(n, M, P) ≤ 1`. -/
theorem awgnMinError_le_one {n M : ℕ} {P : ℝ} (hP : 0 ≤ P) (hM : 1 ≤ M) :
    awgnMinError n M P ≤ 1 := by
  let C : AwgnCode n M :=
    { encoder := fun _ _ => 0
      decoder := fun _ => ⟨0, hM⟩
      measurable_decoder := measurable_const }
  have hC : C.SatisfiesPower P := by
    intro m
    simp only [C, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  refine le_trans (sInf_le ⟨C, hC, rfl⟩) ?_
  unfold awgnAvgErrorProb
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  calc (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, awgnErrorProb C 1 m
      ≤ (M : ℝ≥0∞)⁻¹ * ∑ _m : Fin M, (1 : ℝ≥0∞) := by
        gcongr with m
        exact Known.GaussianChannel.awgnErrorProb_le_one C 1 m
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          ENNReal.inv_mul_cancel hM0 (ENNReal.natCast_ne_top M)]

/-! ### Regression: the reliability function vanishes above capacity -/

/-- **Regression (passes).**  For `P ≥ 0` and `R > ½ ln(1 + P)` (nats), the frozen reliability
    function is exactly `0`: an exponent `E > 0` would force `P_e* → 0` above capacity,
    contradicting `Known.GaussianChannel.awgn_code_converse`. -/
theorem awgnReliability_eq_zero_of_gt {P R : ℝ} (hP : 0 ≤ P)
    (hR : (1 / 2 : ℝ) * Real.log (1 + P) < R) : awgnReliability R P = 0 := by
  set C := (1 / 2 : ℝ) * Real.log (1 + P) with hC
  have hC0 : 0 ≤ C := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hRpos : 0 < R := lt_of_le_of_lt hC0 hR
  refine le_antisymm (sSup_le ?_) bot_le
  rintro e ⟨E, hE0, rfl, hE⟩
  rcases hE0.eq_or_lt with h0 | hEpos
  · rw [← h0, ENNReal.ofReal_zero]
  exfalso
  set d := (R - C) / 2 with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  set η := (R - C) / (2 * R) with hη
  have hηpos : 0 < η := div_pos (by linarith) (by linarith)
  have hηR : (1 - η) * R - C = d := by rw [hη, hd]; field_simp; ring
  obtain ⟨N₀, -, hN₀⟩ := hE (E / 2) (by linarith)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / d)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (4 / (η * E))
  set n := max N₀ (max n₁ n₂) with hn
  have hnN₀ : N₀ ≤ n := le_max_left _ _
  have hn₁' : (n₁ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
  have hn₂' : (n₂ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
  set M := Nat.ceil (Real.exp ((n : ℝ) * R)) with hMdef
  have hMge : Real.exp ((n : ℝ) * R) ≤ (M : ℝ) := Nat.le_ceil _
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr
    (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (Real.exp_pos _)))
  have hlogM : (n : ℝ) * R ≤ Real.log (M : ℝ) := by
    rw [← Real.log_exp ((n : ℝ) * R)]
    exact Real.log_le_log (Real.exp_pos _) hMge
  set a := Real.exp (-(n : ℝ) * (E - E / 2)) with ha
  have hapos : 0 < a := Real.exp_pos _
  have hmin := hN₀ n hnN₀
  have hlt : awgnMinError n M P < ENNReal.ofReal (2 * a) :=
    lt_of_le_of_lt hmin ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  obtain ⟨e', ⟨code, hpow, rfl⟩, he'⟩ := sInf_lt_iff.mp hlt
  have herr : (awgnAvgErrorProb code 1).toReal ≤ 2 * a :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) he'.le
  have hconv := Known.GaussianChannel.awgn_code_converse (N := 1) one_pos hP hM1 code hpow
  rw [div_one] at hconv
  have hx : (n : ℝ) * (E / 2) * (η / 2) ≥ 1 := by
    have h1 : (4 / (η * E) : ℝ) < n := lt_of_lt_of_le hn₂ hn₂'
    have h2 : 4 < (n : ℝ) * (η * E) := by
      rwa [div_lt_iff₀ (by positivity)] at h1
    nlinarith
  have ha_le : 2 * a ≤ η := by
    have hexp : 1 + (n : ℝ) * (E / 2) ≤ Real.exp ((n : ℝ) * (E / 2)) := by
      have := Real.add_one_le_exp ((n : ℝ) * (E / 2)); linarith
    have hprod : a * Real.exp ((n : ℝ) * (E / 2)) = 1 := by
      rw [ha, ← Real.exp_add]; rw [show -(n : ℝ) * (E - E / 2) + (n : ℝ) * (E / 2) = 0 by ring,
        Real.exp_zero]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    set x := (n : ℝ) * (E / 2) with hxdef
    have hx0 : 0 ≤ x := by positivity
    have h1 : a * (1 + x) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hexp hapos.le
      linarith
    have h2 : 2 ≤ η * x := by linarith
    by_contra hcon
    have : 0 < (2 * a - η) * (1 + x) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hlog0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by linarith)]; linarith
  have key : (1 - η) * ((n : ℝ) * R) ≤ (n : ℝ) * C + 1 := by
    calc (1 - η) * ((n : ℝ) * R) ≤ (1 - η) * Real.log (M : ℝ) :=
          mul_le_mul_of_nonneg_left hlogM (by linarith)
      _ ≤ (1 - (awgnAvgErrorProb code 1).toReal) * Real.log (M : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hlog0
      _ ≤ (n : ℝ) * C + 1 := hconv
  have hnd : 1 < (n : ℝ) * d := by
    have h1 : (1 / d : ℝ) < n := lt_of_lt_of_le hn₁ hn₁'
    rwa [div_lt_iff₀ hdpos] at h1
  have : (n : ℝ) * ((1 - η) * R - C) ≤ 1 := by nlinarith
  rw [hηR] at this
  linarith

end InfoTheory.Known.Certificates.AwgnReliabilityLowRate
