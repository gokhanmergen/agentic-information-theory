import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.StationaryGapEvent

/-! A common scale argument for the varying and fixed renewal witnesses. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open MeasureTheory
open scoped ENNReal

theorem meanGap_uniform_bound {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ gap : PMF ℕ, PowerTail β C gap → meanGap gap ≤ ENNReal.ofReal M := by
  let f (k : ℕ) := C * ((k + 1 : ℕ) : ℝ) ^ (-β)
  have hs : Summable f :=
    ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by linarith))).mul_left C
  have hn (k : ℕ) : 0 ≤ f k := mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)
  have hsum : 0 ≤ ∑' k, f k := tsum_nonneg hn
  refine ⟨1 + ∑' k, f k, by linarith, fun gap hp => ?_⟩
  rw [meanGap, tsum_eq_zero_add' (f := gapTail gap) CompleteLattice.summable, gapTail_zero,
    ENNReal.ofReal_add (by norm_num) hsum, ENNReal.ofReal_one,
    ENNReal.ofReal_tsum_of_nonneg hn hs]
  exact add_le_add_right (tsum_le_tsum (fun k => hp (k + 1) (by omega))) _

private theorem no_gapEvent {n s length m : ℕ} (hn : 0 < n) :
    ∃ w : Word n, ¬ gapEvent s length m (List.ofFn w) := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨fun _ => false, ?_⟩
    intro h
    simpa [obeys, List.ofFn_succ, rows, rowsFrom, renewalPrescription] using h.1

/-- A witness with atom mass at least `a L^(-β)` and the required support,
at horizons between `L^(1+β)` and `(2L)^(1+β)`, incurs the full lower rate. -/
theorem ctw_lower_rate_of_gap {β M a : ℝ} (hβ : 1 < β) (hM : 1 ≤ M) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ (length n s : ℕ) (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤),
      L₀ ≤ length → (length : ℝ) ^ (1 + β) ≤ n → (n : ℝ) ≤ (2 * length) ^ (1 + β) →
      8 * s ≤ length → meanGap gap ≤ ENNReal.ofReal M →
      a * (length : ℝ) ^ (-β) ≤ (gap (length - 1)).toReal →
      (n : ℝ≥0∞) * gap.toMeasure {t | ¬ (t < s ∨ t + 1 = length)} ≤
        ENNReal.ofReal (1 / 8) →
      c * (n : ℝ) ^ (1 / (1 + β)) * log2 n ≤
        klDivergence (finiteLaw (renewalBlock gap hμ n)) (finiteLaw (ctwBlock n)) := by
  let d := a / (32 * M)
  let p := (2 * M)⁻¹
  let b := p * min (d / 2) (1 / 16)
  have hMpos : 0 < M := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hb : 0 < b := mul_pos hp (lt_min (by positivity) (by norm_num))
  have hA : 0 ≤ 256 * M / a := by positivity
  have hB : 0 ≤ 1 / d ^ 2 := by positivity
  have hC : 0 ≤ 2 / b := by positivity
  obtain ⟨L₀, h₀⟩ := exists_nat_gt
    (8 + 8 * M + 256 * M / a + 1 / d ^ 2 + 2 / b : ℝ)
  refine ⟨b / (8 * (1 + β)), by positivity, L₀, ?_⟩
  intro L n s gap hμ hL₀ hlo hhi hs hmean hatom htail
  have hL₀' : (L₀ : ℝ) ≤ L := by exact_mod_cast hL₀
  have hL' : (8 : ℝ) ≤ L := by linarith only [h₀, hL₀', hM, hA,
      hB, hC]
  have hL8 : 8 ≤ L := by exact_mod_cast hL'
  have hLpos : 0 < (L : ℝ) := by linarith
  have hLn : (L : ℝ) ≤ n := by
    calc
      _ = (L : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (L : ℝ) ^ (1 + β) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ _ := hlo
  have hnpos : 0 < (n : ℝ) := hLpos.trans_le hLn
  have hn : 0 < n := by exact_mod_cast hnpos
  let k := ⌊(n : ℝ) / (4 * M)⌋₊
  have hk' : (k : ℝ) ≤ (n : ℝ) / (4 * M) := Nat.floor_le (by positivity)
  have hk : k ≤ n := by
    have h : (n : ℝ) / (4 * M) ≤ n := by
      apply (div_le_iff₀ (show 0 < 4 * M by positivity)).2
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show 1 ≤ 4 * M by linarith) hnpos.le
    exact_mod_cast hk'.trans h
  have hk8 : (n : ℝ) / (8 * M) ≤ k := by
    have hN : 8 * M ≤ (n : ℝ) := by
      have h := show 8 * M ≤ (L : ℝ) by linarith only [h₀, hL₀', hA,
        hB, hC]
      exact h.trans hLn
    have hhalf : 1 ≤ (n : ℝ) / (8 * M) := (le_div_iff₀ (by positivity)).2 (by simpa)
    have he : (n : ℝ) / (4 * M) = 2 * ((n : ℝ) / (8 * M)) := by ring
    have ht := Nat.lt_floor_add_one ((n : ℝ) / (4 * M))
    change (n : ℝ) / (4 * M) < (k : ℝ) + 1 at ht
    rw [he] at ht
    linarith
  have hspan : (k : ℝ≥0∞) * meanGap gap ≤ (n : ℝ≥0∞) * ENNReal.ofReal (1 / 4) := by
    refine le_trans (b := (k : ℝ≥0∞) * ENNReal.ofReal M) (by gcongr) ?_
    rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg k), ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    apply ENNReal.ofReal_le_ofReal
    have h := (le_div_iff₀ (show 0 < 4 * M by positivity)).1 hk'
    linarith [show (k : ℝ) * (4 * M) = 4 * ((k : ℝ) * M) by ring]
  have hcount : a * (L : ℝ) / (8 * M) ≤ (k : ℝ) * (gap (L - 1)).toReal := by
    calc
      _ = ((L : ℝ) ^ (1 + β) / (8 * M)) * (a * (L : ℝ) ^ (-β)) := by
        have he : (L : ℝ) ^ (1 + β) * (L : ℝ) ^ (-β) = L := by
          rw [← Real.rpow_add hLpos, show 1 + β + -β = 1 by ring, Real.rpow_one]
        calc
          _ = a * ((L : ℝ) ^ (1 + β) * (L : ℝ) ^ (-β)) / (8 * M) := by rw [he]
          _ = _ := by ring
      _ ≤ _ := mul_le_mul ((div_le_div_of_nonneg_right hlo (by positivity)).trans hk8)
        hatom (by positivity) (Nat.cast_nonneg _)
  have hlarge_count : 32 ≤ (k : ℝ) * (gap (L - 1)).toReal := by
    have hh : 256 * M / a ≤ (L : ℝ) := by
      linarith only [h₀, hL₀', hM, hB, hC]
    have hh' := (div_le_iff₀ ha).1 hh
    exact ((le_div_iff₀ (show 0 < 8 * M by positivity)).2 (by linarith)).trans hcount
  let m := ⌊(k : ℝ) * (gap (L - 1)).toReal / 2⌋₊
  have hm : (m : ℝ) ≤ (k : ℝ) * (gap (L - 1)).toReal / 2 := Nat.floor_le (by positivity)
  have hm' : d * (L : ℝ) ≤ m := by
    have hx := Nat.lt_floor_add_one ((k : ℝ) * (gap (L - 1)).toReal / 2)
    change (k : ℝ) * (gap (L - 1)).toReal / 2 < (m : ℝ) + 1 at hx
    have he : a * (L : ℝ) / (8 * M) = 4 * (d * L) := by dsimp [d]; ring
    rw [he] at hcount
    linarith
  have hlarge : 1 ≤ d ^ 2 * (L : ℝ) := by
    have : 1 / d ^ 2 ≤ (L : ℝ) := by
      linarith only [h₀, hL₀', hM, hA, hC]
    linarith [(div_le_iff₀ (pow_pos hd 2)).1 this]
  have hmass := renewalBlock_gapEvent_mass gap hμ hn hk (by omega : 0 < L)
    hspan htail hlarge_count hm
  have hmupos : 0 < (meanGap gap).toReal :=
    ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le (meanGap_ge_one gap))) hμ
  have hp' : p ≤ (2 * (meanGap gap).toReal)⁻¹ := by
    apply inv_anti₀ (by positivity)
    have he : (meanGap gap).toReal ≤ M := by
      simpa [ENNReal.toReal_ofReal hMpos.le] using (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmean)
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  let h := L / 2
  have hh : h < L := by dsimp [h]; omega
  have hsh : s ≤ h := by dsimp [h]; omega
  have hhalf : (L : ℝ) / 2 ≤ (L - h : ℕ) := by
    have ht : L ≤ 2 * (L - h) := by dsimp [h]; omega
    have ht' : (L : ℝ) ≤ 2 * ((L - h : ℕ) : ℝ) := by exact_mod_cast ht
    linarith
  have hwidth : (L : ℝ) / 4 ≤ (h - s : ℕ) := by
    have ht : L ≤ 4 * (h - s) := by dsimp [h]; omega
    have ht' : (L : ℝ) ≤ 4 * ((h - s : ℕ) : ℝ) := by exact_mod_cast ht
    linarith
  have hfin := ctw_redundancy_ge_length_log (renewalBlock gap hμ n) hd hp hsh hh
    (by omega) hhalf hwidth hm' hlarge (hp'.trans hmass) (no_gapEvent hn)
  have hlogden := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hlogL : 1 ≤ log2 (L : ℝ) := by
    unfold log2
    have hL2 : (2 : ℝ) ≤ L := by linarith
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hL2
    exact (le_div_iff₀ hlogden).2 (by simpa using hlog)
  have hlogn : log2 (n : ℝ) ≤ 2 * (1 + β) * log2 (L : ℝ) := by
    have hpow : (2 * (L : ℝ)) ^ (1 + β) ≤ ((L : ℝ) ^ (2 : ℝ)) ^ (1 + β) :=
      Real.rpow_le_rpow (by positivity) (by rw [Real.rpow_two]; nlinarith) (by positivity)
    have he := Real.log_le_log hnpos (hhi.trans hpow)
    rw [Real.log_rpow (Real.rpow_pos_of_pos hLpos _), Real.log_rpow hLpos] at he
    unfold log2
    apply (div_le_iff₀ hlogden).2
    calc
      _ ≤ (1 + β) * (2 * Real.log L) := he
      _ = _ := by field_simp
  have hexp : (n : ℝ) ^ (1 / (1 + β)) ≤ 2 * L := by
    have he := Real.rpow_le_rpow hnpos.le hhi (show 0 ≤ 1 / (1 + β) by positivity)
    rw [one_div, Real.rpow_rpow_inv (by positivity) (by positivity : (1 + β) ≠ 0)] at he
    simpa only [one_div] using he
  have hrate : (n : ℝ) ^ (1 / (1 + β)) * log2 n ≤ 4 * (1 + β) * (L * log2 L) := by
    calc
      _ ≤ (2 * L) * (2 * (1 + β) * log2 L) :=
        mul_le_mul hexp hlogn (by unfold log2; positivity) (by positivity)
      _ = _ := by ring
  have hb2 : 2 ≤ b * (L : ℝ) := by
    have : 2 / b ≤ (L : ℝ) := by
      linarith only [h₀, hL₀', hM, hA, hB]
    linarith [(div_le_iff₀ hb).1 this]
  calc
    _ = (b / (8 * (1 + β))) * ((n : ℝ) ^ (1 / (1 + β)) * log2 n) := by ring
    _ ≤ (b / (8 * (1 + β))) * (4 * (1 + β) * (L * log2 L)) :=
      mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = b / 2 * (L * log2 L) := by field_simp; ring
    _ ≤ b * (L * log2 L) - 1 := by
      have h := mul_le_mul_of_nonneg_left hlogL (show 0 ≤ b * (L : ℝ) by positivity)
      nlinarith
    _ ≤ _ := by simpa only [b, mul_assoc] using hfin

end InfoTheory.PaperProofs.RenewalCtwRedundancy
