import InfoTheory.PaperProofs.QubitRepetitionSupport.Classical

open scoped BigOperators

namespace InfoTheory.PaperProofs.QubitRepetition

/-- Sign acquired by the all-one word under a phase error. -/
noncomputable def phaseSign {n : ℕ} (w : Fin n → Bool) : ℝ :=
  ∏ i, if w i then -1 else 1

theorem phaseSign_cases {n : ℕ} (w : Fin n → Bool) :
    phaseSign w = 1 ∨ phaseSign w = -1 := by
  have h : phaseSign w ^ 2 = 1 ^ 2 := by
    rw [phaseSign, sq, ← Finset.prod_mul_distrib]
    have hprod : (∏ i, (if w i then (-1 : ℝ) else 1) *
        (if w i then -1 else 1)) = ∏ _ : Fin n, (1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i _
      cases w i <;> norm_num
    rw [hprod]
    simp
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

/-- Probability that independent phase noise has odd parity. -/
noncomputable def phaseError (q : ℝ) (n : ℕ) : ℝ := (1 - (1 - 2 * q)^n) / 2

theorem sum_noiseWord_mul_phaseSign (q : ℝ) (n : ℕ) :
    ∑ w : Fin n → Bool, noiseWord q w * phaseSign w = (1 - 2 * q)^n := by
  simp only [noiseWord, phaseSign, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin n) b => noiseBit q b * (if b then -1 else 1))]
  have h : (∑ b : Bool, noiseBit q b * if b then (-1 : ℝ) else 1) = 1 - 2 * q := by
    simp [noiseBit]
    ring
  simpa only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem sum_odd_phase (q : ℝ) (n : ℕ) :
    ∑ w : Fin n → Bool, (if phaseSign w = -1 then noiseWord q w else 0) =
      phaseError q n := by
  classical
  have h (w : Fin n → Bool) : (if phaseSign w = -1 then noiseWord q w else 0) =
      (noiseWord q w - noiseWord q w * phaseSign w) * (1 / 2) := by
    rcases phaseSign_cases w with hs | hs <;> rw [hs] <;> norm_num <;> ring
  simp only [h, ← Finset.sum_mul, Finset.sum_sub_distrib, sum_noiseWord,
    sum_noiseWord_mul_phaseSign, phaseError, div_eq_mul_inv, one_mul]

theorem phaseError_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (n : ℕ) :
    0 ≤ phaseError q n := by
  unfold phaseError
  have h : (1 - 2 * q)^n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  positivity [sub_nonneg.mpr h]

theorem phaseError_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (n : ℕ) :
    phaseError q n ≤ (n : ℝ) * q := by
  induction n with
  | zero => simp [phaseError]
  | succ n ih =>
    have h : (1 - 2 * q)^n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hmul := mul_le_mul_of_nonneg_right h hq
    simp only [phaseError, pow_succ, Nat.cast_succ] at *
    nlinarith only [ih, hmul]

private theorem negMulLog_half : Real.negMulLog (1 / 2 : ℝ) = (1 / 2) * Real.log 2 := by
  rw [Real.negMulLog, one_div, Real.log_inv]
  ring

private theorem entropy_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.negMulLog ((a + b) / 2) - (Real.negMulLog a + Real.negMulLog b) / 2 =
      ((a + b) / 2) * (Real.log 2 - Real.binEntropy (a / (a + b))) := by
  let m := (a + b) / 2
  let t := a / (a + b)
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hma : m * t = a * (1 / 2) := by dsimp [m, t]; field_simp [hab]
  have hmb : m * (1 - t) = b * (1 / 2) := by dsimp [m, t]; field_simp [hab]; ring
  have hs₁ := congrArg Real.negMulLog hma
  have hs₂ := congrArg Real.negMulLog hmb
  rw [Real.negMulLog_mul, Real.negMulLog_mul, negMulLog_half] at hs₁ hs₂
  change Real.negMulLog m - (Real.negMulLog a + Real.negMulLog b) / 2 =
    m * (Real.log 2 - Real.binEntropy t)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linear_combination hs₁ + hs₂

/-- The entropy gained by hiding the fair bit that was repeated. -/
theorem received_entropy_sub {p : ℝ} (hp : 0 < p) (hp' : p < 1) (n : ℕ) :
    (∑ w : Fin n → Bool, Real.negMulLog (received p w)) -
      (∑ w : Fin n → Bool, Real.negMulLog (noiseWord p w)) =
      Real.log 2 - conditionalEntropy p n := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨flipWord, flipWord, by intro w; funext i; simp [flipWord],
      by intro w; funext i; simp [flipWord]⟩
  have hflip : (∑ w : Fin n → Bool, Real.negMulLog (noiseWord p (flipWord w))) =
      ∑ w : Fin n → Bool, Real.negMulLog (noiseWord p w) :=
    e.sum_comp (fun w => Real.negMulLog (noiseWord p w))
  have h (w : Fin n → Bool) := entropy_split (noiseWord_pos hp hp' w)
    (noiseWord_pos hp hp' (flipWord w))
  have hs : (∑ w : Fin n → Bool, (Real.negMulLog (received p w) -
      (Real.negMulLog (noiseWord p w) + Real.negMulLog (noiseWord p (flipWord w))) * (1 / 2))) =
      ∑ w : Fin n → Bool, received p w *
        (Real.log 2 - Real.binEntropy (noiseWord p w / (noiseWord p w + noiseWord p (flipWord w)))) :=
    Finset.sum_congr rfl (fun w _ => by simpa only [received, div_eq_mul_inv, one_div, one_mul] using h w)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, hflip,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_received, one_mul] at hs
  unfold conditionalEntropy
  linarith only [hs]

/-- Classical entropy of a pair consisting of a Bernoulli word and an independent phase parity. -/
theorem phase_product_entropy (p q : ℝ) (n : ℕ) :
    (∑ w : Fin n → Bool, ∑ b : Bool,
      Real.negMulLog (noiseWord p w * noiseBit (phaseError q n) b)) =
      (∑ w : Fin n → Bool, Real.negMulLog (noiseWord p w)) + Real.binEntropy (phaseError q n) := by
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_noiseWord, one_mul]
  have h : (∑ b : Bool, noiseBit (phaseError q n) b) = 1 := by simp [noiseBit]
  have h' : (∑ b : Bool, Real.negMulLog (noiseBit (phaseError q n) b)) =
      Real.binEntropy (phaseError q n) := by
    simp [noiseBit, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [h, h', one_mul]

end InfoTheory.PaperProofs.QubitRepetition

run_cmd do
  for result in #[``InfoTheory.PaperProofs.QubitRepetition.sum_odd_phase,
      ``InfoTheory.PaperProofs.QubitRepetition.phaseError_le,
      ``InfoTheory.PaperProofs.QubitRepetition.received_entropy_sub,
      ``InfoTheory.PaperProofs.QubitRepetition.phase_product_entropy] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
