import InfoTheory.Problems.AwgnReliabilityLowRate
import InfoTheory.Known.GaussianChannel

/-!
# Finiteness of the frozen AWGN reliability function at positive rates

For the frozen objects of `InfoTheory.Problems.AwgnReliabilityLowRate` (unit noise variance,
per-codeword power `∑ᵢ x(m)ᵢ² ≤ nP`, average error, `M = ⌈e^{nR}⌉`) we prove a
non-asymptotic exponential lower bound on the error probability of *every* code with at least
two messages,

  `P_e*(n, M, P) ≥ ½ · exp(-(4nP + 2))`            (`awgnMinError_ge`),

and deduce that the reliability function is finite at every positive rate:

  `awgnReliability R P ≤ 4P`  for `R > 0` (any real `P`)   (`awgnReliability_le_four_mul`).

We also record that `awgnReliability R P` is nondecreasing in `P` (`awgnReliability_mono_power`),
by nesting of the power constraints.

This closes the item "finiteness of `awgnReliability` below capacity" listed as *not certified*
in `InfoTheory.Known.Certificates.AwgnReliabilityLowRate`: the frozen `ℝ≥0∞`-valued reliability
is never the junk value `⊤` at `R > 0`, so the frozen `Statement` compares two genuine finite
exponents.  The constant `4P` is crude (Shannon 1959 gives `E(R, P) ≤ P/4` for `R > 0`); the
point is a kernel-checked certificate on the exact frozen objects.

## Proof idea
The change-of-measure inequality `Known.GaussianChannel.awgn_message_bound` (with reference law
`N(0, I)`, i.e. the KL divergence `D(N(d, I) ‖ N(0, I)) = ‖d‖²/2`) gives, for every measurable
`B`, `P_d(B) ln c - (c - 1) P_0(B) ≤ ‖d‖²/2`.  Translating the noise, if message `m'` is decoded
correctly with probability `s ≥ ½`, then for every other message `m` the noise mass of the set
"`x(m) + Z` is decoded as `m'`" is at least `exp(-(‖x(m') - x(m)‖² + 2))`, and
`‖x(m') - x(m)‖² ≤ 4nP`.  Either the average error is `≥ ½`, or some message has success
`≥ ½`, and then all `M - 1 ≥ M/2` other messages have error `≥ exp(-(4nP + 2))`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnReliabilityFinite

open InfoTheory InfoTheory.Problems.AwgnReliabilityLowRate InfoTheory.Known.GaussianChannel

/-- KL change of measure between `N(d, I)` and `N(0, I)` on a measurable set. -/
lemma shift_bound {n : ℕ} (d : Fin n → ℝ) {B : Set (Fin n → ℝ)} (hB : MeasurableSet B)
    {c : ℝ} (hc : 1 ≤ c) :
    (awgnBlockLaw n 1 d).real B * Real.log c - (c - 1) * (awgnNoise n 1).real B ≤
      (∑ i, d i ^ 2) / 2 := by
  have h := awgn_message_bound (N := 1) (S := 1) one_pos one_pos d hB hc
  rw [integral_awgnBlockLLR one_pos one_pos] at h
  have hQ : awgnRefLaw n 1 = awgnNoise n 1 := rfl
  rw [hQ] at h
  have hs : ∑ i, ((1 / 2 : ℝ) * Real.log (1 / 1) - 1 / 2 + (d i ^ 2 + 1) / (2 * 1)) =
      (∑ i, d i ^ 2) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [div_one, Real.log_one, mul_zero, zero_sub, mul_one]
    ring
  linarith

/-- If `N(d, I)` gives mass `≥ ½` to a measurable set `B`, then `N(0, I)` gives it mass at
    least `exp(-(‖d‖² + 2))`. -/
lemma noise_mass_ge {n : ℕ} (d : Fin n → ℝ) {B : Set (Fin n → ℝ)} (hB : MeasurableSet B)
    (hs : 1 / 2 ≤ (awgnBlockLaw n 1 d).real B) :
    Real.exp (-(∑ i, d i ^ 2 + 2)) ≤ (awgnNoise n 1).real B := by
  set K := ∑ i, d i ^ 2 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  set c := Real.exp (K + 2) with hc
  have hc1 : 1 < c := by
    rw [hc, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hb := shift_bound d hB hc1.le
  rw [hc, Real.log_exp] at hb
  set q := (awgnNoise n 1).real B with hq
  have hq0 : 0 ≤ q := measureReal_nonneg
  have h1 : 1 ≤ (c - 1) * q := by nlinarith
  have h2 : 1 ≤ c * q := by nlinarith
  have hcpos : 0 < c := Real.exp_pos _
  rw [Real.exp_neg, ← hc]
  rw [inv_eq_one_div, div_le_iff₀ hcpos]
  linarith

/-- Pairwise bound: if message `m'` has error `≤ ½`, every other message `m` has error at least
    `exp(-(‖x(m') - x(m)‖² + 2))`. -/
lemma errorProb_ge_of_pair {n M : ℕ} (C : AwgnCode n M) {m m' : Fin M} (hmm : m ≠ m')
    (hs : (awgnErrorProb C 1 m').toReal ≤ 1 / 2) :
    Real.exp (-(∑ i, (C.encoder m' i - C.encoder m i) ^ 2 + 2)) ≤
      (awgnErrorProb C 1 m).toReal := by
  set d : Fin n → ℝ := C.encoder m' - C.encoder m with hd
  set B : Set (Fin n → ℝ) := {z | C.decoder (C.encoder m + z) = m'} with hB
  have hBm : MeasurableSet B :=
    (C.measurable_decoder.comp (measurable_const_add (C.encoder m)))
      (measurableSet_singleton m')
  -- success of `m'` equals the `N(d, I)` mass of `B`
  have hsucc : (awgnBlockLaw n 1 d).real B = 1 - (awgnErrorProb C 1 m').toReal := by
    rw [awgnBlockLaw_eq_map, measureReal_def, Measure.map_apply (measurable_const_add d) hBm]
    have hset : (fun z => d + z) ⁻¹' B = {z | C.decoder (C.encoder m' + z) ≠ m'}ᶜ := by
      ext z
      simp only [Set.mem_preimage, hB, Set.mem_ofPred_eq, Set.mem_compl_iff, not_not, hd]
      have : C.encoder m + (C.encoder m' - C.encoder m + z) = C.encoder m' + z := by abel
      rw [this]
    rw [hset, prob_compl_eq_one_sub]
    · unfold awgnErrorProb
      rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    · exact (measurableSet_error C m').preimage (measurable_const_add (C.encoder m'))
  have hge := noise_mass_ge d hBm (by rw [hsucc]; linarith)
  have hsub : B ⊆ {z | C.decoder (C.encoder m + z) ≠ m} := by
    intro z hz
    simp only [hB, Set.mem_ofPred_eq] at hz
    simp only [Set.mem_ofPred_eq, hz]
    exact Ne.symm hmm
  have hmono : (awgnNoise n 1).real B ≤ (awgnErrorProb C 1 m).toReal := by
    unfold awgnErrorProb
    exact measureReal_mono hsub
  have hdd : ∑ i, d i ^ 2 = ∑ i, (C.encoder m' i - C.encoder m i) ^ 2 := by
    simp only [hd, Pi.sub_apply]
  rw [hdd] at hge
  linarith

/-- Two codewords obeying the power constraint are at squared distance at most `4nP`. -/
lemma sqDist_le {n : ℕ} {P : ℝ} (x y : Fin n → ℝ) (hx : ∑ i, x i ^ 2 ≤ (n : ℝ) * P)
    (hy : ∑ i, y i ^ 2 ≤ (n : ℝ) * P) :
    ∑ i, (x i - y i) ^ 2 ≤ 4 * ((n : ℝ) * P) := by
  have h : ∑ i, (x i - y i) ^ 2 ≤ ∑ i, (2 * x i ^ 2 + 2 * y i ^ 2) :=
    Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (x i + y i)])
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  linarith

/-- **Exponential lower bound on the average error of every code.**  Every `(n, M)` AWGN code
    with `M ≥ 2` messages and `∑ᵢ x(m)ᵢ² ≤ nP` has average error at least
    `½ exp(-(4nP + 2))` (unit noise variance). -/
theorem avgErrorProb_ge {n M : ℕ} {P : ℝ} (hM : 2 ≤ M) (C : AwgnCode n M)
    (hpow : C.SatisfiesPower P) :
    (1 / 2) * Real.exp (-(4 * ((n : ℝ) * P) + 2)) ≤ (awgnAvgErrorProb C 1).toReal := by
  set a := Real.exp (-(4 * ((n : ℝ) * P) + 2)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := by
    rw [ha, Real.exp_le_one_iff]
    by_contra hneg
    push Not at hneg
    -- `nP ≥ 0` because some codeword has a nonnegative energy bounded by `nP`
    have h0 := hpow ⟨0, by omega⟩
    have : 0 ≤ ∑ i, C.encoder ⟨0, by omega⟩ i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    linarith
  rw [awgnAvgErrorProb_toReal]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  set e : Fin M → ℝ := fun m => (awgnErrorProb C 1 m).toReal with he
  have he0 : ∀ m, 0 ≤ e m := fun m => ENNReal.toReal_nonneg
  by_cases hex : ∃ m', e m' ≤ 1 / 2
  · obtain ⟨m', hm'⟩ := hex
    have hbig : ∀ m ∈ Finset.univ.erase m', a ≤ e m := by
      intro m hm
      have hne : m ≠ m' := Finset.ne_of_mem_erase hm
      have h1 := errorProb_ge_of_pair C hne hm'
      have h2 := sqDist_le (C.encoder m') (C.encoder m) (hpow m') (hpow m)
      have h3 : a ≤ Real.exp (-(∑ i, (C.encoder m' i - C.encoder m i) ^ 2 + 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      exact h3.trans h1
    have hsum1 : ∑ m ∈ Finset.univ.erase m', e m ≤ ∑ m, e m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun m _ _ => he0 m)
    have hsum2 := Finset.card_nsmul_le_sum (Finset.univ.erase m') e a hbig
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at hsum2
    have hS : ((M : ℝ) - 1) * a ≤ ∑ m, e m := hsum2.trans hsum1
    rw [one_div (M : ℝ), inv_mul_eq_div, le_div_iff₀ hMpos]
    nlinarith
  · push Not at hex
    have hS : ∑ _m : Fin M, (1 / 2 : ℝ) ≤ ∑ m, e m :=
      Finset.sum_le_sum (fun m _ => (hex m).le)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hS
    rw [one_div (M : ℝ), inv_mul_eq_div, le_div_iff₀ hMpos]
    nlinarith

/-- **Lower bound on the frozen minimum error probability**:
    `awgnMinError n M P ≥ ½ exp(-(4nP + 2))` for `M ≥ 2`. -/
theorem awgnMinError_ge {n M : ℕ} {P : ℝ} (hM : 2 ≤ M) :
    ENNReal.ofReal ((1 / 2) * Real.exp (-(4 * ((n : ℝ) * P) + 2))) ≤ awgnMinError n M P := by
  refine le_sInf ?_
  rintro e ⟨C, hpow, rfl⟩
  rw [ENNReal.ofReal_le_iff_le_toReal (awgnAvgErrorProb_ne_top (by omega) C 1)]
  exact avgErrorProb_ge hM C hpow

/-- `⌈e^{nR}⌉ ≥ 2` for `n ≥ 1`, `R > 0`. -/
lemma two_le_ceil_exp {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (hR : 0 < R) :
    2 ≤ Nat.ceil (Real.exp ((n : ℝ) * R)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 < Real.exp ((n : ℝ) * R) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)
  have h2 : (1 : ℝ) < (Nat.ceil (Real.exp ((n : ℝ) * R)) : ℝ) :=
    lt_of_lt_of_le h1 (Nat.le_ceil _)
  have h3 : 1 < Nat.ceil (Real.exp ((n : ℝ) * R)) := by exact_mod_cast h2
  omega

/-- **Finiteness of the frozen reliability function**: for every rate `R > 0` and power `P`,
    `awgnReliability R P ≤ 4P`; in particular it is never the junk value `⊤`. -/
theorem awgnReliability_le_four_mul {R P : ℝ} (hR : 0 < R) :
    awgnReliability R P ≤ ENNReal.ofReal (4 * P) := by
  refine sSup_le ?_
  rintro e ⟨E, hE0, rfl, hE⟩
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt
  push Not at hlt
  set ε := (E - 4 * P) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨N₀, hN₀pos, hN₀⟩ := hE ε hεpos
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((2 + Real.log 2) / ε)
  set n := max N₀ n₁ with hn
  have hnN₀ : N₀ ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := le_trans hN₀pos hnN₀
  have hn₁' : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_right N₀ n₁
  have hup := hN₀ n hnN₀
  have hlow := awgnMinError_ge (n := n) (P := P) (two_le_ceil_exp hn1 hR)
  have hcomb := hlow.trans hup
  rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hcomb
  -- `½ e^{-(4nP+2)} ≤ e^{-n(E-ε)}` with `E - ε = 4P + ε`
  have hEε : -(n : ℝ) * (E - ε) = -(4 * ((n : ℝ) * P)) - (n : ℝ) * ε := by
    rw [hε]; ring
  rw [hEε] at hcomb
  have hlog2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hkey : Real.exp (-(4 * ((n : ℝ) * P) + 2)) ≤
      Real.exp (Real.log 2 + (-(4 * ((n : ℝ) * P)) - (n : ℝ) * ε)) := by
    rw [Real.exp_add, hlog2]
    linarith
  rw [Real.exp_le_exp] at hkey
  have hnε : (2 + Real.log 2) < (n : ℝ) * ε := by
    have := (div_lt_iff₀ hεpos).mp (lt_of_lt_of_le hn₁ hn₁')
    linarith
  linarith

/-- The frozen reliability function is finite at every positive rate. -/
theorem awgnReliability_ne_top {R P : ℝ} (hR : 0 < R) :
    awgnReliability R P ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (awgnReliability_le_four_mul hR)

/-- More power can only help: `P ≤ P'` implies `awgnMinError n M P' ≤ awgnMinError n M P`. -/
theorem awgnMinError_anti {n M : ℕ} {P P' : ℝ} (hPP : P ≤ P') :
    awgnMinError n M P' ≤ awgnMinError n M P := by
  refine sInf_le_sInf ?_
  rintro e ⟨C, hpow, rfl⟩
  refine ⟨C, fun m => (hpow m).trans ?_, rfl⟩
  exact mul_le_mul_of_nonneg_left hPP (Nat.cast_nonneg n)

/-- The frozen reliability function is nondecreasing in the power `P`. -/
theorem awgnReliability_mono_power {R P P' : ℝ} (hPP : P ≤ P') :
    awgnReliability R P ≤ awgnReliability R P' := by
  refine sSup_le_sSup ?_
  rintro e ⟨E, hE0, rfl, hE⟩
  refine ⟨E, hE0, rfl, fun ε hε => ?_⟩
  obtain ⟨N₀, hN₀, h⟩ := hE ε hε
  exact ⟨N₀, hN₀, fun n hn => (awgnMinError_anti hPP).trans (h n hn)⟩

run_cmd do
  for result in #[``shift_bound, ``noise_mass_ge, ``errorProb_ge_of_pair, ``sqDist_le,
      ``avgErrorProb_ge, ``awgnMinError_ge, ``two_le_ceil_exp, ``awgnReliability_le_four_mul,
      ``awgnReliability_ne_top, ``awgnMinError_anti, ``awgnReliability_mono_power] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AwgnReliabilityFinite
