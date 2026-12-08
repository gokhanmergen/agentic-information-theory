import Mathlib

/-!
# Finite certificate for the V-sandwich exact cone on `W_B = (X, BEC(9/20), BSC(11/100))`

Formalizes the finite (non-information-theoretic) part of Claims 2–3 of
`attempts/more-capable-bc-three-receivers/2026-12-08-claude-opus-5-5-v-sandwich-cone.md`.

The virtual channel is `V = EBSC(a, r)` with `a = 27/80`, `r = 9/50`: a noiseless copy of the
binary input with probability `a`, and `BSC(r)` otherwise (flag observed). Write
`u_r = (1 - 2r)^2 = 256/625` and `u_p = (1 - 2p)^2 = 1521/2500` for `p = 11/100`.

* `binEntropy_nine_fiftieths` : `h(9/50) > 36/53` bits, i.e. `a + (1-a)(1 - h(r)) < 11/20`
  (`ebsc_capacity_lt`), the more-capable condition `BEC(9/20) ⪰ V`.
* `binEntropy_eleven_hundredths` : `h(11/100) > 9/20` bits, i.e. `W_B` is a more-capable chain.
* `ln_certificate` : for every `x ∈ [0,1)`,
  `a/(1-x) + (1-a) u_r/(1-u_r x) - u_p/(1-u_p x) ≥ 0`, the exact second-derivative criterion
  for `V ⪰_ln BSC(11/100)`.

Entropies are in nats in Mathlib (`Real.binEntropy`); a bit-valued bound `h > c` is stated as
`c * log 2 < binEntropy`.
-/

namespace InfoTheory.PaperProofs.MoreCapableVSandwichCertificate

open Real

/-- Integer form of `h(9/50) > 36/53` bits: `2^1800 · 9^477 · 41^2173 < 50^2650`. -/
theorem nat_ineq_nine_fiftieths : 2 ^ 1800 * 9 ^ 477 * 41 ^ 2173 < 50 ^ 2650 := by
  decide +kernel

/-- Integer form of `h(11/100) > 9/20` bits: `2^900 · 11^220 · 89^1780 < 100^2000`. -/
theorem nat_ineq_eleven_hundredths : 2 ^ 900 * 11 ^ 220 * 89 ^ 1780 < 100 ^ 2000 := by
  decide +kernel

theorem binEntropy_nine_fiftieths :
    (36 / 53 : ℝ) * Real.log 2 < Real.binEntropy (9 / 50) := by
  have h2 := (Nat.cast_lt (α := ℝ)).mpr nat_ineq_nine_fiftieths
  have hlog := Real.log_lt_log (by positivity) h2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have c2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have cm : ((9 : ℕ) : ℝ) = 9 := by norm_num
  have ckm : ((41 : ℕ) : ℝ) = 41 := by norm_num
  have ck : ((50 : ℕ) : ℝ) = 50 := by norm_num
  rw [c2, cm, ckm, ck] at hlog
  have e2 : (1 : ℝ) - 9 / 50 = 41 / 50 := by norm_num
  have e1 : Real.log (9 / 50) = Real.log 9 - Real.log 50 :=
    Real.log_div (by norm_num) (by norm_num)
  have e3 : Real.log (41 / 50) = Real.log 41 - Real.log 50 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [Real.binEntropy, e2, Real.log_inv, Real.log_inv, e1, e3]
  push_cast at hlog
  nlinarith [hlog]

theorem binEntropy_eleven_hundredths :
    (9 / 20 : ℝ) * Real.log 2 < Real.binEntropy (11 / 100) := by
  have h2 := (Nat.cast_lt (α := ℝ)).mpr nat_ineq_eleven_hundredths
  have hlog := Real.log_lt_log (by positivity) h2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have c2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have cm : ((11 : ℕ) : ℝ) = 11 := by norm_num
  have ckm : ((89 : ℕ) : ℝ) = 89 := by norm_num
  have ck : ((100 : ℕ) : ℝ) = 100 := by norm_num
  rw [c2, cm, ckm, ck] at hlog
  have e2 : (1 : ℝ) - 11 / 100 = 89 / 100 := by norm_num
  have e1 : Real.log (11 / 100) = Real.log 11 - Real.log 100 :=
    Real.log_div (by norm_num) (by norm_num)
  have e3 : Real.log (89 / 100) = Real.log 89 - Real.log 100 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [Real.binEntropy, e2, Real.log_inv, Real.log_inv, e1, e3]
  push_cast at hlog
  nlinarith [hlog]

/-- Capacity of `EBSC(27/80, 9/50)` (in bits, `a + (1-a)(1 - h(r))`) is `< 11/20`, the capacity
of `BEC(9/20)`. -/
theorem ebsc_capacity_lt :
    (27 / 80 : ℝ) + (1 - 27 / 80) * (1 - Real.binEntropy (9 / 50) / Real.log 2) < 11 / 20 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := binEntropy_nine_fiftieths
  have : (36 / 53 : ℝ) < Real.binEntropy (9 / 50) / Real.log 2 := by
    rw [lt_div_iff₀ hl]; linarith
  nlinarith

/-- Exact less-noisy certificate: the second-derivative criterion
`a/(1-x) + (1-a) u_r/(1-u_r x) - u_p/(1-u_p x) ≥ 0` on `[0,1)`. -/
theorem ln_certificate (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ (27 / 80 : ℝ) / (1 - x) + (1 - 27 / 80) * (256 / 625) / (1 - 256 / 625 * x)
      - (1521 / 2500) / (1 - 1521 / 2500 * x) := by
  have d1 : 0 < 1 - x := by linarith
  have d2 : 0 < 1 - 256 / 625 * x := by nlinarith
  have d3 : 0 < 1 - 1521 / 2500 * x := by nlinarith
  rw [div_add_div _ _ d1.ne' d2.ne', div_sub_div _ _ (mul_pos d1 d2).ne' d3.ne']
  apply div_nonneg
  · ring_nf; nlinarith
  · positivity

end InfoTheory.PaperProofs.MoreCapableVSandwichCertificate

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.MoreCapableVSandwichCertificate.nat_ineq_nine_fiftieths,
      ``InfoTheory.PaperProofs.MoreCapableVSandwichCertificate.nat_ineq_eleven_hundredths,
      ``InfoTheory.PaperProofs.MoreCapableVSandwichCertificate.binEntropy_nine_fiftieths,
      ``InfoTheory.PaperProofs.MoreCapableVSandwichCertificate.binEntropy_eleven_hundredths,
      ``InfoTheory.PaperProofs.MoreCapableVSandwichCertificate.ebsc_capacity_lt,
      ``InfoTheory.PaperProofs.MoreCapableVSandwichCertificate.ln_certificate] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
