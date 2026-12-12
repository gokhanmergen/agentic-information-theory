import InfoTheory.PaperProofs.QubitRepetitionSupport.Pauli

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.QubitRepetition

/-- Amplitude of a noise word in the canonical Pauli Kraus representation. -/
noncomputable def rootWord (p : ℝ) {n : ℕ} (x : Fin n → Bool) : ℝ :=
  ∏ i, Real.sqrt (noiseBit p (x i))

theorem rootWord_mul_self {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {n : ℕ} (w : Fin n → Bool) : rootWord p w * rootWord p w = noiseWord p w := by
  rw [rootWord, ← Finset.prod_mul_distrib, noiseWord]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.mul_self_sqrt]
  cases w i <;> simp [noiseBit, hp, sub_nonneg.mpr hp']

/-- Relabel the Kraus words by the independent words of bit and phase flips. -/
def krausWords (n : ℕ) : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Fin 4) where
  toFun x i := krausBits (x.1 i, x.2 i)
  invFun s := (fun i => (krausBits.symm (s i)).1, fun i => (krausBits.symm (s i)).2)
  left_inv x := by ext i <;> simp
  right_inv s := by funext i; simp

/-- Image of a constant input word under a specified Pauli error. -/
def translated {n : ℕ} (x : Fin n → Bool) (b : Bool) : Fin n → Bool :=
  fun i => xor (x i) b

theorem translated_cases {n : ℕ} (x : Fin n → Bool) :
    translated x false = x ∧ translated x true = flipWord x := by
  constructor <;> funext i <;> cases h : x i <;> simp [translated, flipWord, h]

/-- A tensor Kraus operator acts on each constant codeword by a single
translation with a possible phase sign. -/
theorem flipKraus_power_const (p q : ℝ) {n : ℕ} (x z w : Fin n → Bool) (b : Bool) :
    kronPowerMat n (fun i => flipKraus p q (x i, z i))
        (wordIndex n w) (wordIndex n (fun _ => b)) =
      ((if w = translated x b then rootWord p x * rootWord q z *
        (if b then phaseSign z else 1) else 0 : ℝ) : ℂ) := by
  classical
  rw [kronPower_entry]
  simp only [flipKraus_entry, ← Complex.ofReal_prod]
  congr 1
  by_cases hw : w = translated x b
  · subst w
    simp only [translated, ite_true, rootWord, ← Finset.prod_mul_distrib]
    cases b
    · simp
    · simp only [Bool.and_true, ite_true, phaseSign, ← Finset.prod_mul_distrib]
  · rw [ite_eq_right hw]
    have hne : ¬ ∀ i, w i = translated x b i := fun h => hw (funext h)
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right hi

theorem translated_involutive {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    translated (translated x b) b = x := by
  cases b
  · simp only [(translated_cases _).1]
  · simp only [(translated_cases _).2]
    funext i
    simp [flipWord]

private theorem translated_eq_iff {n : ℕ} (w x : Fin n → Bool) (b : Bool) :
    w = translated x b ↔ x = translated w b := by
  constructor <;> intro h <;> rw [h, translated_involutive]

/-- Pairing two matrices through the diagonal two-codeword input. -/
theorem repetition_matrix_entry {n : ℕ}
    (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (i j : Fin (2 ^ n)) :
    (A * (repetitionState n).mat * Bᴴ) i j =
      ∑ b : Bool, A i (wordIndex n (fun _ => b)) *
        star (B j (wordIndex n (fun _ => b))) * (1 / 2 : ℂ) := by
  simp only [repetitionState, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ite_mul, zero_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Matrix elements of the output state of independent Pauli flips applied
to the fair mixture of constant codewords. -/
theorem repetition_output_eq {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    channelPowerApply (independentFlipChannel p q hp hp' hq hq') n (repetitionState n).mat =
      Matrix.diagonal fun i => (received p ((wordIndex n).symm i) : ℂ) := by
  classical
  ext i j
  obtain ⟨u, rfl⟩ := (wordIndex n).surjective i
  obtain ⟨v, rfl⟩ := (wordIndex n).surjective j
  rw [channelPowerApply]
  simp only [Matrix.sum_apply]
  change (∑ c : Fin n → Fin 4,
    ((kronPowerMat n fun i => (independentFlipChannel p q hp hp' hq hq').kraus (c i)) *
      (repetitionState n).mat *
      (kronPowerMat n fun i => (independentFlipChannel p q hp hp' hq hq').kraus (c i))ᴴ)
      (wordIndex n u) (wordIndex n v)) = _
  rw [← (krausWords n).sum_comp (fun c =>
    ((kronPowerMat n fun i => (independentFlipChannel p q hp hp' hq hq').kraus (c i)) *
      (repetitionState n).mat *
      (kronPowerMat n fun i => (independentFlipChannel p q hp hp' hq hq').kraus (c i))ᴴ)
      (wordIndex n u) (wordIndex n v))]
  let K (x z : Fin n → Bool) := kronPowerMat n (fun i => flipKraus p q (x i, z i))
  have hk (a : (Fin n → Bool) × (Fin n → Bool)) :
      (fun i => (independentFlipChannel p q hp hp' hq hq').kraus (krausWords n a i)) =
        (fun i => flipKraus p q (a.1 i, a.2 i)) := by
    funext i
    change flipKraus p q (krausBits.symm (krausBits (a.1 i, a.2 i))) = _
    rw [Equiv.symm_apply_apply]
  simp_rw [hk]
  change (∑ a : (Fin n → Bool) × (Fin n → Bool),
    (K a.1 a.2 * (repetitionState n).mat * (K a.1 a.2)ᴴ) (wordIndex n u) (wordIndex n v)) = _
  simp_rw [repetition_matrix_entry]
  simp only [Fintype.sum_prod_type]
  have hprod (x z w : Fin n → Bool) (b : Bool) :
      K x z (wordIndex n w) (wordIndex n (fun _ => b)) =
        ((if w = translated x b then rootWord p x * rootWord q z *
          (if b then phaseSign z else 1) else 0 : ℝ) : ℂ) :=
    flipKraus_power_const p q x z w b
  simp_rw [hprod, Complex.star_def, Complex.conj_ofReal]
  by_cases huv : u = v
  · subst v
    have hs (x z : Fin n → Bool) (b : Bool) :
        ((if u = translated x b then rootWord p x * rootWord q z *
            (if b then phaseSign z else 1) else 0 : ℝ) : ℂ) *
          ((if u = translated x b then rootWord p x * rootWord q z *
            (if b then phaseSign z else 1) else 0 : ℝ) : ℂ) * (1 / 2 : ℂ) =
          if x = translated u b then (noiseWord p x : ℂ) * noiseWord q z * (1 / 2 : ℂ) else 0 := by
      by_cases hx : u = translated x b
      · have hx' := (translated_eq_iff u x b).mp hx
        rw [ite_eq_left hx, ite_eq_left hx']
        have hsign : (if b then phaseSign z else (1 : ℝ)) *
            (if b then phaseSign z else (1 : ℝ)) = 1 := by
          cases b
          · simp
          · rcases phaseSign_cases z with hz | hz <;> norm_num [hz]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        apply congrArg (fun r : ℝ => (r : ℂ) * (1 / 2))
        calc
          _ = rootWord p x * rootWord p x * (rootWord q z * rootWord q z) *
              ((if b then phaseSign z else 1) * (if b then phaseSign z else 1)) := by ring
          _ = _ := by rw [rootWord_mul_self hp hp', rootWord_mul_self hq hq', hsign, mul_one]
      · have hx' : x ≠ translated u b := fun h => hx ((translated_eq_iff u x b).mpr h)
        rw [ite_eq_right hx, ite_eq_right hx']
        simp
    simp_rw [hs]
    rw [Finset.sum_comm]
    have hzsum (z : Fin n → Bool) :
        (∑ x : Fin n → Bool, ∑ b : Bool,
          if x = translated u b then (noiseWord p x : ℂ) * noiseWord q z * (1 / 2 : ℂ) else 0) =
          (∑ b : Bool, (noiseWord p (translated u b) : ℂ)) * noiseWord q z * (1 / 2 : ℂ) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul]
    simp_rw [hzsum, ← Finset.sum_mul, ← Finset.mul_sum]
    have hqsum : (∑ z : Fin n → Bool, (noiseWord q z : ℂ)) = 1 := by
      exact_mod_cast sum_noiseWord q n
    rw [hqsum, mul_one]
    simp [translated_cases, received, add_comm, div_eq_mul_inv, add_mul]
  · have hz (x z : Fin n → Bool) (b : Bool) :
      ((if u = translated x b then rootWord p x * rootWord q z *
          (if b then phaseSign z else 1) else 0 : ℝ) : ℂ) *
        ((if v = translated x b then rootWord p x * rootWord q z *
          (if b then phaseSign z else 1) else 0 : ℝ) : ℂ) * (1 / 2 : ℂ) = 0 := by
      by_cases hx : u = translated x b
      · have hx' : v ≠ translated x b := fun h => huv (hx.trans h.symm)
        simp [hx, hx']
      · simp [hx]
    simp_rw [hz, Finset.sum_const_zero]
    simp [huv]

end InfoTheory.PaperProofs.QubitRepetition

run_cmd do
  for result in #[``InfoTheory.PaperProofs.QubitRepetition.rootWord_mul_self,
      ``InfoTheory.PaperProofs.QubitRepetition.flipKraus_power_const,
      ``InfoTheory.PaperProofs.QubitRepetition.repetition_output_eq] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
