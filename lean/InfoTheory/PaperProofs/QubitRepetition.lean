import InfoTheory.PaperProofs.QubitRepetitionSupport.Environment
import InfoTheory.Bridge.Quantum

/-!
# Long-block repetition estimate for independent qubit flips

The finite repetition spectrum has a received-word law on the output side
and an independent noise-word and phase-parity law on the environment side.
We bound their entropy difference using the Bhattacharyya overlap and the
binary conditional entropy of the fair repeated bit.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.QubitRepetition

/-- Block length for the repetition construction. -/
noncomputable def repetitionLength (δ : ℝ) : ℕ := ⌈2 / δ^2⌉₊

/-- Entropy difference in bits for the two repetition spectra. -/
noncomputable def spectralInformation (p q : ℝ) (n : ℕ) : ℝ :=
  ((∑ w : Fin n → Bool, Real.negMulLog (received p w)) -
    ∑ w : Fin n → Bool, ∑ b : Bool,
      Real.negMulLog (noiseWord p w * noiseBit (phaseError q n) b)) / Real.log 2

theorem spectralInformation_eq {p : ℝ} (hp : 0 < p) (hp' : p < 1) (q : ℝ) (n : ℕ) :
    spectralInformation p q n =
      (Real.log 2 - conditionalEntropy p n - Real.binEntropy (phaseError q n)) /
        Real.log 2 := by
  unfold spectralInformation
  rw [phase_product_entropy, ← sub_sub, received_entropy_sub hp hp']

theorem repetitionLength_pos {δ : ℝ} (hδ : 0 < δ) : 0 < repetitionLength δ := by
  exact Nat.one_le_ceil_iff.mpr (by positivity)

theorem repetitionLength_mul_sq_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    (repetitionLength δ : ℝ) * δ^2 ≤ 33 / 16 := by
  have h := (Nat.ceil_lt_add_one (show 0 ≤ (2 / δ^2 : ℝ) by positivity)).le
  have hn := mul_le_mul_of_nonneg_right h (sq_nonneg δ)
  have hsq : δ^2 ≤ 1 / 16 := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ')]
  have heq : (2 / δ^2 + 1) * δ^2 = 2 + δ^2 := by field_simp
  rw [heq] at hn
  exact hn.trans (by linarith)

private theorem exp_neg_four_half_le : Real.exp (-4) / 2 ≤ 1 / 100 := by
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hpow : (50 : ℝ) ≤ Real.exp 4 := by
    calc
      50 ≤ (27 / 10 : ℝ)^4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he _
      _ = Real.exp 4 := by norm_num
  have h := (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 50)).2 hpow
  rw [Real.exp_neg]
  linarith only [h]

/-- The output and environment spectra give at least one third of a bit of
coherent information over the chosen repetition block. -/
theorem spectralInformation_repetition_ge {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    1 / 3 ≤ spectralInformation (1 / 2 - δ) (δ^2 / 20) (repetitionLength δ) := by
  let p := 1 / 2 - δ
  let q := δ ^ 2 / 20
  let j := repetitionLength δ
  have hp : 0 < p := by dsimp [p]; linarith
  have hp' : p < 1 := by dsimp [p]; linarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q ≤ 1 / 2 := by
    dsimp [q]
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ')]
  have hj : 2 ≤ (j : ℝ) * δ^2 := by
    have h := Nat.le_ceil (2 / δ^2)
    exact (div_le_iff₀ (sq_pos_of_pos hδ)).mp h
  have herr : ∑ w : Fin j → Bool, errorMass p w ≤ 1 / 100 := by
    refine (repetition_error_le hδ.le (by linarith) j).trans (le_trans ?_ exp_neg_four_half_le)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.exp_monotone (by linarith only [hj])
  have hnon : 0 ≤ ∑ w : Fin j → Bool, errorMass p w := by
    apply Finset.sum_nonneg
    intro w _
    exact div_nonneg (le_min (noiseWord_pos hp hp' w).le
      (noiseWord_pos hp hp' (flipWord w)).le) (by norm_num)
  have hphase : phaseError q j ≤ 1 / 9 := by
    refine (phaseError_le hq hq' j).trans ?_
    dsimp only [q, j]
    linarith only [repetitionLength_mul_sq_le hδ hδ']
  have hsum := binEntropy_small_sum hnon herr (phaseError_nonneg hq hq' j) hphase
  have hcond := conditionalEntropy_le hp hp' j
  change 1 / 3 ≤ spectralInformation p q j
  rw [spectralInformation_eq hp hp']
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith only [hsum, hcond])

/-- The rate of the repetition spectra is at least δ²/9 bits per channel use. -/
theorem spectralInformation_repetition_rate {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    δ^2 / 9 ≤ spectralInformation (1 / 2 - δ) (δ^2 / 20) (repetitionLength δ) /
      (repetitionLength δ : ℝ) := by
  have hj : 0 < (repetitionLength δ : ℝ) := by exact_mod_cast repetitionLength_pos hδ
  apply (le_div_iff₀ hj).2
  linarith only [repetitionLength_mul_sq_le hδ hδ', spectralInformation_repetition_ge hδ hδ']

/-- Any channel whose repetition input realizes the displayed spectral entropy
difference has quantum capacity at least δ²/9. -/
theorem capacity_ge_of_repetition_spectra {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (N : QuantumChannel 2 2) (ρ : DensityMatrix (2 ^ repetitionLength δ))
    (hspectra : coherentInfoN N (repetitionLength δ) ρ =
      spectralInformation (1 / 2 - δ) (δ^2 / 20) (repetitionLength δ)) :
    δ^2 / 9 ≤ quantumCapacity N := by
  have hj := repetitionLength_pos hδ
  calc
    δ^2 / 9 ≤ spectralInformation (1 / 2 - δ) (δ^2 / 20) (repetitionLength δ) /
        (repetitionLength δ : ℝ) := spectralInformation_repetition_rate hδ hδ'
    _ = coherentInfoN N (repetitionLength δ) ρ / (repetitionLength δ : ℝ) := by rw [hspectra]
    _ ≤ coherentInfoRegN N (repetitionLength δ) :=
      Known.Certificates.QuantumCapacitySingleLetter.le_coherentInfoRegN N hj ρ
    _ ≤ quantumCapacity N :=
      Known.Certificates.QuantumCapacitySingleLetter.coherentInfoRegN_le_quantumCapacity N hj

private theorem negPLogP_eq_div {x : ℝ} (hx : 0 ≤ x) :
    negPLogP x = Real.negMulLog x / Real.log 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp [negPLogP, Real.negMulLog]
  · simp [negPLogP, not_le_of_gt hx', Real.negMulLog, log2]
    ring

/-- For independent Pauli flips, the coherent information of the fair mixture
of constant input words equals the difference of the two classical spectra. -/
theorem coherentInfo_repetition_eq {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (n : ℕ) :
    coherentInfoN (independentFlipChannel p q hp hp' hq (hq'.trans (by norm_num)))
      n (repetitionState n) = spectralInformation p q n := by
  have hq'' : q ≤ 1 := hq'.trans (by norm_num)
  have hphase : phaseError q n ≤ 1 := by
    unfold phaseError
    have hpow : 0 ≤ (1 - 2 * q)^n := pow_nonneg (by linarith) _
    linarith only [hpow]
  unfold coherentInfoN spectralInformation
  rw [repetition_output_eq hp hp' hq hq'', repetition_environment_factor hp hp' hq hq'']
  change matEntropy (Matrix.diagonal fun i => (received p ((wordIndex n).symm i) : ℂ)) -
    matEntropy (environmentFactor p q n * (environmentFactor p q n)ᴴ) = _
  rw [Bridge.matEntropy_mul_conjTranspose_eq_conjTranspose_mul (environmentFactor p q n),
    repetition_environment_diagonal hp hp' hq hq'', Bridge.matEntropy_diag_real,
    Bridge.matEntropy_diag_real]
  rw [← (wordIndex n).sum_comp]
  rw [← (spectrumIndex n).sum_comp]
  simp only [Equiv.comp_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have hout (w : Fin n → Bool) : negPLogP (received p w) =
      Real.negMulLog (received p w) / Real.log 2 := by
    apply negPLogP_eq_div
    exact div_nonneg (add_nonneg (noiseWord_nonneg hp hp' _) (noiseWord_nonneg hp hp' _))
      (by norm_num)
  have henv (w : Fin n → Bool) (b : Bool) :
      negPLogP (noiseWord p w * noiseBit (phaseError q n) b) =
        Real.negMulLog (noiseWord p w * noiseBit (phaseError q n) b) / Real.log 2 := by
    apply negPLogP_eq_div
    refine mul_nonneg (noiseWord_nonneg hp hp' w) ?_
    cases b <;> simp [noiseBit, sub_nonneg.mpr hphase, phaseError_nonneg hq hq']
  simp_rw [hout, henv, div_eq_mul_inv, ← Finset.sum_mul]
  ring

private theorem phase_parameter_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    δ^2 / 20 ≤ 1 / 2 := by
  nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ')]

/-- Independent Pauli family in the computational-basis repetition coordinates. -/
noncomputable def repetitionChannel (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    QuantumChannel 2 2 :=
  independentFlipChannel (1 / 2 - δ) (δ^2 / 20)
    (by linarith) (by linarith) (by positivity)
    ((phase_parameter_le hδ hδ').trans (by norm_num))

/-- The independent Pauli family has quantum capacity at least δ²/9. -/
theorem repetitionChannel_capacity_ge {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    δ^2 / 9 ≤ quantumCapacity (repetitionChannel δ hδ hδ') := by
  apply capacity_ge_of_repetition_spectra hδ hδ' _ (repetitionState (repetitionLength δ))
  exact coherentInfo_repetition_eq (by linarith) (by linarith) (by positivity)
    (phase_parameter_le hδ hδ') _

end InfoTheory.PaperProofs.QubitRepetition

run_cmd do
  for result in #[``InfoTheory.PaperProofs.QubitRepetition.spectralInformation_repetition_ge,
      ``InfoTheory.PaperProofs.QubitRepetition.spectralInformation_repetition_rate,
      ``InfoTheory.PaperProofs.QubitRepetition.capacity_ge_of_repetition_spectra,
      ``InfoTheory.PaperProofs.QubitRepetition.coherentInfo_repetition_eq,
      ``InfoTheory.PaperProofs.QubitRepetition.repetitionChannel_capacity_ge] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
