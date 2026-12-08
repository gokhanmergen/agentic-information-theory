import InfoTheory.Problems.ZeroErrorMacAdder
import InfoTheory.Known.Certificates.ZeroErrorMacAdder

/-!
# Zero-error binary adder MAC: the capacity is not attained at short blocklengths

`zeroErrorAdderMACSumCapacity` is the supremum `C` of the sum rates
`(log₂|A| + log₂|B|)/n` of uniquely decodable pairs. The frozen `Statement` asks whether
`C` is attained at some finite blocklength.

* `capacity_ge_log2_240_div_6`: `log₂ 240 / 6 ≤ C`. The witness is a six-bit pair with
  `12 · 20 = 240` distinct sums, checked by `decide +kernel`.
* `rate_lt_capacity_of_card_mul_le`: if `|A|·|B| ≤ P` and `P^6 < 240^n`, then the pair has
  rate strictly below `C`.
* `not_attained_of_card_bound`: if every uniquely decodable pair of length `n` has
  `|A|·|B| ≤ P` with `P^6 < 240^n`, then no pair of length `n` attains `C`.
* `not_attained_at_one`, `not_attained_at_two`: the exact optima `M(1) = 2` and `M(2) = 6`
  are exhaustive Lean checks (`regression_n1`, `regression_n2` in the certificate module).
  Hence `C` is not attained at `n = 1` or `n = 2`.
* `attaining_length_ge_three`: `Statement` implies that some pair of length `n ≥ 3` attains `C`.
* `attaining_length_ge_six_of_small_optima`: assume the optima `M(3) ≤ 14`, `M(4) ≤ 36` and
  `M(5) ≤ 90`. These are external exhaustive computations, taken as hypotheses here. Then
  `Statement` implies that some pair of length `n ≥ 6` attains `C`. The margins are
  `14^6 < 240^3`, `36^6 < 240^4` and `90^6 < 240^5`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength

open InfoTheory InfoTheory.Known

/-- A word is written as an integer, with coordinate zero the least significant bit. -/
def bits (a : ℕ) (i : Fin 6) : Fin 2 :=
  Fin.ofNat 2 (a / 2 ^ i.val)

/-- The twelve-word first code of the six-bit `12 × 20` pair. -/
def codeA : Finset (Fin 6 → Fin 2) :=
  ({0, 3, 5, 10, 20, 24, 39, 43, 53, 58, 60, 63} : Finset ℕ).image bits

/-- The twenty-word second code of the six-bit `12 × 20` pair. -/
def codeB : Finset (Fin 6 → Fin 2) :=
  ({0, 13, 14, 19, 22, 25, 29, 30, 31, 32, 38, 41, 44, 45, 46, 49, 50, 51, 54, 57} :
    Finset ℕ).image bits

theorem codeA_card : codeA.card = 12 := by decide +kernel

theorem codeB_card : codeB.card = 20 := by decide +kernel

/-- Base-three integer encoding of the six coordinate sums. -/
def signature (p : (Fin 6 → Fin 2) × (Fin 6 → Fin 2)) : ℕ :=
  ∑ i : Fin 6, ((p.1 i).val + (p.2 i).val) * 3 ^ i.val

set_option maxRecDepth 10000 in
theorem signature_card : ((codeA ×ˢ codeB).image signature).card = 240 := by
  decide +kernel

theorem isAdderMACCode_of_signature_injective (C D : Finset (Fin 6 → Fin 2))
    (hEq : ((C ×ˢ D).image signature).card = (C ×ˢ D).card) : IsAdderMACCode 6 C D := by
  intro a ha a' ha' b hb b' hb' he
  have hInj := Finset.injOn_of_card_image_eq hEq
  have hSig : signature (a, b) = signature (a', b') := by
    unfold signature
    exact Finset.sum_congr rfl fun i _ => by simp only; rw [he i]
  have hPair := hInj (Finset.mem_product.2 ⟨ha, hb⟩) (Finset.mem_product.2 ⟨ha', hb'⟩) hSig
  exact ⟨congrArg Prod.fst hPair, congrArg Prod.snd hPair⟩

/-- The six-bit pair is uniquely decodable: its `240` sums are distinct. -/
theorem code_isAdderMACCode : IsAdderMACCode 6 codeA codeB := by
  refine isAdderMACCode_of_signature_injective codeA codeB ?_
  rw [signature_card, Finset.card_product, codeA_card, codeB_card]

/-- `log₂ 240 / 6 ≤ C`. -/
theorem capacity_ge_log2_240_div_6 : log2 240 / 6 ≤ zeroErrorAdderMACSumCapacity := by
  have hA : codeA.Nonempty := Finset.card_pos.mp (by rw [codeA_card]; decide)
  have hB : codeB.Nonempty := Finset.card_pos.mp (by rw [codeB_card]; decide)
  have hRate : (log2 (codeA.card : ℝ) + log2 (codeB.card : ℝ)) / (6 : ℝ) ≤
      zeroErrorAdderMACSumCapacity :=
    le_csSup zeroErrorAdderMAC_set_bddAbove
      ⟨6, codeA, codeB, by decide, hA, hB, code_isAdderMACCode, rfl⟩
  have hLog : log2 (12 : ℝ) + log2 20 = log2 240 := by
    unfold log2
    rw [← add_div, ← Real.log_mul (by norm_num : (12 : ℝ) ≠ 0) (by norm_num : (20 : ℝ) ≠ 0)]
    norm_num
  simpa only [codeA_card, codeB_card, Nat.cast_ofNat, hLog] using hRate

/-- A pair with `|A|·|B| ≤ P` and `P^6 < 240^n` has rate strictly below the capacity. -/
theorem rate_lt_capacity_of_card_mul_le {n : ℕ} {A B : Finset (Fin n → Fin 2)} (hn : 0 < n)
    (hA : A.Nonempty) (hB : B.Nonempty) {P : ℕ} (hP : A.card * B.card ≤ P)
    (hPow : P ^ 6 < 240 ^ n) :
    (log2 (A.card : ℝ) + log2 (B.card : ℝ)) / (n : ℝ) < zeroErrorAdderMACSumCapacity := by
  refine lt_of_lt_of_le ?_ capacity_ge_log2_240_div_6
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hABpos : (0 : ℝ) < (A.card : ℝ) * B.card := mul_pos hApos hBpos
  have hPreal : (A.card : ℝ) * B.card ≤ (P : ℝ) := by exact_mod_cast hP
  have hPpos : (0 : ℝ) < P := lt_of_lt_of_le hABpos hPreal
  have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- log(|A||B|) ≤ log P
  have h1 : Real.log ((A.card : ℝ) * B.card) ≤ Real.log P := Real.log_le_log hABpos hPreal
  -- 6 log P < n log 240
  have hPowR : ((P : ℝ)) ^ 6 < (240 : ℝ) ^ n := by exact_mod_cast hPow
  have h2 : Real.log ((P : ℝ) ^ 6) < Real.log ((240 : ℝ) ^ n) :=
    Real.log_lt_log (pow_pos hPpos 6) hPowR
  rw [Real.log_pow, Real.log_pow] at h2
  have hsum : log2 (A.card : ℝ) + log2 (B.card : ℝ) =
      Real.log ((A.card : ℝ) * B.card) / Real.log 2 := by
    unfold log2
    rw [Real.log_mul hApos.ne' hBpos.ne', add_div]
  rw [hsum, div_div, div_lt_div_iff₀ (mul_pos hL2 hnpos) (by norm_num : (0 : ℝ) < 6)]
  unfold log2
  rw [div_mul_eq_mul_div, lt_div_iff₀ hL2]
  push_cast at h2
  nlinarith [h1, h2, hL2, hnpos]

/-- If every uniquely decodable pair of length `n` has `|A|·|B| ≤ P` with `P^6 < 240^n`,
then no pair of length `n` attains the capacity. -/
theorem not_attained_of_card_bound {n : ℕ} (hn : 0 < n) {P : ℕ}
    (hM : ∀ A B : Finset (Fin n → Fin 2), IsAdderMACCode n A B → A.card * B.card ≤ P)
    (hPow : P ^ 6 < 240 ^ n) (A B : Finset (Fin n → Fin 2)) (hA : A.Nonempty)
    (hB : B.Nonempty) (h : IsAdderMACCode n A B) :
    (log2 (A.card : ℝ) + log2 (B.card : ℝ)) / (n : ℝ) ≠ zeroErrorAdderMACSumCapacity :=
  (rate_lt_capacity_of_card_mul_le hn hA hB (hM A B h) hPow).ne

/-- The capacity is not attained at blocklength `1` (`M(1) = 2`, `2^6 < 240`). -/
theorem not_attained_at_one (A B : Finset (Fin 1 → Fin 2)) (hA : A.Nonempty)
    (hB : B.Nonempty) (h : IsAdderMACCode 1 A B) :
    (log2 (A.card : ℝ) + log2 (B.card : ℝ)) / ((1 : ℕ) : ℝ) ≠ zeroErrorAdderMACSumCapacity :=
  not_attained_of_card_bound one_pos
    (InfoTheory.Known.Certificates.ZeroErrorMacAdder.regression_n1.2) (by norm_num) A B hA hB h

/-- The capacity is not attained at blocklength `2` (`M(2) = 6`, `6^6 < 240^2`). -/
theorem not_attained_at_two (A B : Finset (Fin 2 → Fin 2)) (hA : A.Nonempty)
    (hB : B.Nonempty) (h : IsAdderMACCode 2 A B) :
    (log2 (A.card : ℝ) + log2 (B.card : ℝ)) / ((2 : ℕ) : ℝ) ≠ zeroErrorAdderMACSumCapacity :=
  not_attained_of_card_bound two_pos
    (InfoTheory.Known.Certificates.ZeroErrorMacAdder.regression_n2.2) (by norm_num) A B hA hB h

/-- Attainment at a given length, as in `Statement`. -/
def AttainedAt (n : ℕ) : Prop :=
  ∃ A B : Finset (Fin n → Fin 2), A.Nonempty ∧ B.Nonempty ∧ IsAdderMACCode n A B ∧
    (log2 (A.card : ℝ) + log2 (B.card : ℝ)) / (n : ℝ) = zeroErrorAdderMACSumCapacity

theorem statement_iff_exists_attainedAt :
    InfoTheory.Problems.ZeroErrorMacAdder.Statement ↔ ∃ n, 0 < n ∧ AttainedAt n := by
  constructor
  · rintro ⟨n, A, B, hn, hA, hB, h, he⟩
    exact ⟨n, hn, A, B, hA, hB, h, he⟩
  · rintro ⟨n, hn, A, B, hA, hB, h, he⟩
    exact ⟨n, A, B, hn, hA, hB, h, he⟩

theorem not_attainedAt_of_card_bound {n : ℕ} (hn : 0 < n) {P : ℕ}
    (hM : ∀ A B : Finset (Fin n → Fin 2), IsAdderMACCode n A B → A.card * B.card ≤ P)
    (hPow : P ^ 6 < 240 ^ n) : ¬ AttainedAt n := by
  rintro ⟨A, B, hA, hB, h, he⟩
  exact not_attained_of_card_bound hn hM hPow A B hA hB h he

/-- `Statement` forces attainment at some blocklength `n ≥ 3`. -/
theorem attaining_length_ge_three (hS : InfoTheory.Problems.ZeroErrorMacAdder.Statement) :
    ∃ n, 3 ≤ n ∧ AttainedAt n := by
  obtain ⟨n, hn, hAt⟩ := statement_iff_exists_attainedAt.mp hS
  refine ⟨n, ?_, hAt⟩
  by_contra hlt
  interval_cases n
  · exact not_attainedAt_of_card_bound one_pos
      InfoTheory.Known.Certificates.ZeroErrorMacAdder.regression_n1.2 (by norm_num) hAt
  · exact not_attainedAt_of_card_bound two_pos
      InfoTheory.Known.Certificates.ZeroErrorMacAdder.regression_n2.2 (by norm_num) hAt

/-- Conditional on the exhaustive optima `M(3) ≤ 14`, `M(4) ≤ 36` and `M(5) ≤ 90`, which are
external computations and enter here as hypotheses, `Statement` forces attainment at some
blocklength `n ≥ 6`. -/
theorem attaining_length_ge_six_of_small_optima
    (h3 : ∀ A B : Finset (Fin 3 → Fin 2), IsAdderMACCode 3 A B → A.card * B.card ≤ 14)
    (h4 : ∀ A B : Finset (Fin 4 → Fin 2), IsAdderMACCode 4 A B → A.card * B.card ≤ 36)
    (h5 : ∀ A B : Finset (Fin 5 → Fin 2), IsAdderMACCode 5 A B → A.card * B.card ≤ 90)
    (hS : InfoTheory.Problems.ZeroErrorMacAdder.Statement) :
    ∃ n, 6 ≤ n ∧ AttainedAt n := by
  obtain ⟨n, hn3, hAt⟩ := attaining_length_ge_three hS
  refine ⟨n, ?_, hAt⟩
  by_contra hlt
  interval_cases n
  · exact not_attainedAt_of_card_bound (by norm_num) h3 (by norm_num) hAt
  · exact not_attainedAt_of_card_bound (by norm_num) h4 (by norm_num) hAt
  · exact not_attainedAt_of_card_bound (by norm_num) h5 (by norm_num) hAt

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength.code_isAdderMACCode,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength.capacity_ge_log2_240_div_6,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength.rate_lt_capacity_of_card_mul_le,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength.not_attained_of_card_bound,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength.not_attained_at_one,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength.not_attained_at_two,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength.statement_iff_exists_attainedAt,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength.not_attainedAt_of_card_bound,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength.attaining_length_ge_three,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength.attaining_length_ge_six_of_small_optima] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength
