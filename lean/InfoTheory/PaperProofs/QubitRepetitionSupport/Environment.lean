import InfoTheory.PaperProofs.QubitRepetitionSupport.Output

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.QubitRepetition

open Known.Certificates.QuantumCapacitySingleLetter (channelPowerCompApply_eq gramMat)

/-- The indexing of tensor Kraus operators in the Core complementary channel. -/
def environmentIndex (n : ℕ) : ((Fin n → Bool) × (Fin n → Bool)) ≃ Fin (4 ^ n) :=
  (krausWords n).trans finFunctionFinEquiv

/-- A parity label for the sign of the phase errors. -/
noncomputable def oddPhase {n : ℕ} (z : Fin n → Bool) : Bool := by
  classical
  exact decide (phaseSign z = -1)

theorem phaseSign_eq_iff_oddPhase_eq {n : ℕ} (z z' : Fin n → Bool) :
    phaseSign z = phaseSign z' ↔ oddPhase z = oddPhase z' := by
  classical
  rcases phaseSign_cases z with h | h <;> rcases phaseSign_cases z' with h' | h' <;>
    norm_num [oddPhase, h, h']

/-- The entries of the complementary state vanish between distinct bit-error words
or distinct phase parities. Each surviving block is an outer product. -/
theorem repetition_environment_entry {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) (x z x' z' : Fin n → Bool) :
    channelPowerCompApply (independentFlipChannel p q hp hp' hq hq') n (repetitionState n).mat
        (environmentIndex n (x,z)) (environmentIndex n (x',z')) =
      ((if x = x' ∧ oddPhase z = oddPhase z' then
        rootWord p x * rootWord q z * (rootWord p x' * rootWord q z') else 0 : ℝ) : ℂ) := by
  classical
  rw [channelPowerCompApply_eq]
  have hk (a : (Fin n → Bool) × (Fin n → Bool)) :
      (fun i => (independentFlipChannel p q hp hp' hq hq').kraus
        (finFunctionFinEquiv.symm (environmentIndex n a) i)) =
        (fun i => flipKraus p q (a.1 i, a.2 i)) := by
    funext i
    change flipKraus p q (krausBits.symm (finFunctionFinEquiv.symm (environmentIndex n a) i)) = _
    simp only [environmentIndex, Equiv.trans_apply, Equiv.symm_apply_apply]
    change flipKraus p q (krausBits.symm (krausBits (a.1 i, a.2 i))) = _
    rw [Equiv.symm_apply_apply]
  change (kronPowerMat n (fun i => (independentFlipChannel p q hp hp' hq hq').kraus
      (finFunctionFinEquiv.symm (environmentIndex n (x,z)) i)) * (repetitionState n).mat *
        (kronPowerMat n (fun i => (independentFlipChannel p q hp hp' hq hq').kraus
          (finFunctionFinEquiv.symm (environmentIndex n (x',z')) i)))ᴴ).trace = _
  rw [hk (x,z), hk (x',z')]
  simp only [Matrix.trace, Matrix.diag, repetition_matrix_entry]
  rw [Finset.sum_comm]
  let amp (x z : Fin n → Bool) (b : Bool) :=
    rootWord p x * rootWord q z * (if b then phaseSign z else 1)
  have hsum (b : Bool) :
      (∑ i : Fin (2 ^ n),
        kronPowerMat n (fun i => flipKraus p q (x i, z i)) i (wordIndex n fun _ => b) *
          star (kronPowerMat n (fun i => flipKraus p q (x' i, z' i)) i (wordIndex n fun _ => b)) *
          (1 / 2 : ℂ)) =
        if x = x' then (amp x z b : ℂ) * amp x' z' b * (1 / 2 : ℂ) else 0 := by
    rw [← (wordIndex n).sum_comp]
    simp_rw [flipKraus_power_const, Complex.star_def, Complex.conj_ofReal]
    change (∑ w : Fin n → Bool,
      ((if w = translated x b then amp x z b else 0 : ℝ) : ℂ) *
        ((if w = translated x' b then amp x' z' b else 0 : ℝ) : ℂ) * (1 / 2 : ℂ)) = _
    by_cases hx : x = x'
    · subst x'
      simp only [ite_true]
      have ht (w : Fin n → Bool) :
        ((if w = translated x b then amp x z b else 0 : ℝ) : ℂ) *
            ((if w = translated x b then amp x z' b else 0 : ℝ) : ℂ) * (1 / 2 : ℂ) =
          if w = translated x b then (amp x z b : ℂ) * amp x z' b * (1 / 2 : ℂ) else 0 := by
        by_cases hw : w = translated x b <;> simp [hw]
      simp_rw [ht]
      simp
    · have hx' : translated x b ≠ translated x' b := by
        intro h
        apply hx
        simpa only [translated_involutive] using congrArg (fun w => translated w b) h
      simp only [hx, ite_false]
      apply Finset.sum_eq_zero
      intro w _
      by_cases hw : w = translated x b
      · have hw' : w ≠ translated x' b := fun h => hx' (hw.symm.trans h)
        rw [ite_eq_left hw, ite_eq_right hw']
        simp
      · rw [ite_eq_right hw]
        simp
  simp_rw [hsum]
  by_cases hx : x = x'
  · subst x'
    rcases phaseSign_cases z with hz | hz <;> rcases phaseSign_cases z' with hz' | hz' <;>
      norm_num [amp, oddPhase, hz, hz'] <;> ring
  · simp [hx]

private theorem ofReal_ite {P : Prop} [Decidable P] (x y : ℝ) :
    ((if P then x else y : ℝ) : ℂ) = if P then (x : ℂ) else (y : ℂ) := by
  split <;> simp_all

/-- Spectral labels indexed by a bit-error word and a phase parity. -/
def spectrumIndex (n : ℕ) : ((Fin n → Bool) × Bool) ≃ Fin (2 ^ n * 2) :=
  (Equiv.prodCongr (wordIndex n) finTwoEquiv.symm).trans finProdFinEquiv

/-- Stinespring environment factor after collecting the two phase parity sectors. -/
noncomputable def environmentFactor (p q : ℝ) (n : ℕ) :
    Matrix (Fin (4 ^ n)) (Fin (2 ^ n * 2)) ℂ := by
  classical
  exact Matrix.of fun i j =>
    let (x,z) := (environmentIndex n).symm i
    let (w,b) := (spectrumIndex n).symm j
    ((if x = w ∧ oddPhase z = b then rootWord p x * rootWord q z else 0 : ℝ) : ℂ)

theorem environmentFactor_entry (p q : ℝ) (n : ℕ) (x z w : Fin n → Bool) (b : Bool) :
    environmentFactor p q n (environmentIndex n (x,z)) (spectrumIndex n (w,b)) =
      ((if x = w ∧ oddPhase z = b then rootWord p x * rootWord q z else 0 : ℝ) : ℂ) := by
  classical
  simp [environmentFactor]

theorem repetition_environment_factor {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    channelPowerCompApply (independentFlipChannel p q hp hp' hq hq') n (repetitionState n).mat =
      environmentFactor p q n * (environmentFactor p q n)ᴴ := by
  classical
  ext i j
  obtain ⟨⟨x,z⟩, rfl⟩ := (environmentIndex n).surjective i
  obtain ⟨⟨x',z'⟩, rfl⟩ := (environmentIndex n).surjective j
  rw [repetition_environment_entry, Matrix.mul_apply]
  rw [← (spectrumIndex n).sum_comp]
  simp only [Matrix.conjTranspose_apply]
  let a : (Fin n → Bool) × Bool := (x, oddPhase z)
  let a' : (Fin n → Bool) × Bool := (x', oddPhase z')
  have ht (t : (Fin n → Bool) × Bool) :
      environmentFactor p q n (environmentIndex n (x,z)) (spectrumIndex n t) =
        if a = t then (rootWord p x : ℂ) * rootWord q z else 0 := by
    rcases t with ⟨w,b⟩
    rw [environmentFactor_entry]
    simp [a, Prod.mk.injEq, ofReal_ite]
  have ht' (t : (Fin n → Bool) × Bool) :
      environmentFactor p q n (environmentIndex n (x',z')) (spectrumIndex n t) =
        if a' = t then (rootWord p x' : ℂ) * rootWord q z' else 0 := by
    rcases t with ⟨w,b⟩
    rw [environmentFactor_entry]
    simp [a', Prod.mk.injEq, ofReal_ite]
  simp_rw [ht, ht']
  symm
  calc
    _ = ∑ t, if a = t then
          (rootWord p x : ℂ) * rootWord q z *
            (if a' = t then (rootWord p x' : ℂ) * rootWord q z' else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : a = t <;> by_cases h' : a' = t <;> simp [h, h', Complex.conj_ofReal]
    _ = _ := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ofReal_ite]
      have hh : a' = a ↔ x = x' ∧ oddPhase z = oddPhase z' := by
        simp [a, a', Prod.mk.injEq, eq_comm]
      by_cases h : x = x' ∧ oddPhase z = oddPhase z'
      · simp [h, hh.mpr h]
      · have h' : a' ≠ a := fun e => h (hh.mp e)
        simp [h, h']

theorem sum_phaseLaw (q : ℝ) (n : ℕ) (b : Bool) :
    ∑ z : Fin n → Bool, (if oddPhase z = b then noiseWord q z else 0) =
      noiseBit (phaseError q n) b := by
  classical
  cases b
  · have h (z : Fin n → Bool) :
        (if oddPhase z = false then noiseWord q z else 0) =
          noiseWord q z - (if phaseSign z = -1 then noiseWord q z else 0) := by
      by_cases hz : phaseSign z = -1 <;> simp [oddPhase, hz]
    simp only [h, Finset.sum_sub_distrib, sum_noiseWord, sum_odd_phase, noiseBit, Bool.false_eq_true,
      ite_false]
  · simpa [noiseBit, oddPhase] using sum_odd_phase q n

/-- The factor in the opposite order is diagonal with independent bit-word and phase parity. -/
theorem repetition_environment_diagonal {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    (environmentFactor p q n)ᴴ * environmentFactor p q n =
      Matrix.diagonal fun i => (((noiseWord p ((spectrumIndex n).symm i).1 *
        noiseBit (phaseError q n) ((spectrumIndex n).symm i).2 : ℝ)) : ℂ) := by
  classical
  ext i j
  obtain ⟨⟨w,b⟩, rfl⟩ := (spectrumIndex n).surjective i
  obtain ⟨⟨w',b'⟩, rfl⟩ := (spectrumIndex n).surjective j
  rw [Matrix.mul_apply, ← (environmentIndex n).sum_comp]
  simp only [Matrix.conjTranspose_apply]
  let a : (Fin n → Bool) × Bool := (w,b)
  let a' : (Fin n → Bool) × Bool := (w',b')
  have hterm (t : (Fin n → Bool) × (Fin n → Bool)) :
      star (environmentFactor p q n (environmentIndex n t) (spectrumIndex n a)) *
          environmentFactor p q n (environmentIndex n t) (spectrumIndex n a') =
        ((if a = a' ∧ t.1 = w ∧ oddPhase t.2 = b then
          noiseWord p t.1 * noiseWord q t.2 else 0 : ℝ) : ℂ) := by
    rcases t with ⟨x,z⟩
    simp only [a, a', environmentFactor_entry, Complex.star_def, Complex.conj_ofReal]
    by_cases h : x = w ∧ oddPhase z = b
    · by_cases h' : x = w' ∧ oddPhase z = b'
      · have hw : w = w' := h.1.symm.trans h'.1
        have hb : b = b' := h.2.symm.trans h'.2
        subst w'
        subst b'
        rw [ite_eq_left h]
        have he : (w,b) = (w,b) ∧ x = w ∧ oddPhase z = b := ⟨rfl,h⟩
        rw [ite_eq_left he, ← Complex.ofReal_mul]
        apply congrArg Complex.ofReal
        calc
          _ = rootWord p x * rootWord p x * (rootWord q z * rootWord q z) := by ring
          _ = _ := by rw [rootWord_mul_self hp hp', rootWord_mul_self hq hq']
      · have ha : (w,b) ≠ (w',b') := by
          rintro he
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          exact h' h
        rw [ite_eq_left h, ite_eq_right h', ite_eq_right (fun e => ha e.1)]
        simp
    · have he : ¬ ((w,b) = (w',b') ∧ x = w ∧ oddPhase z = b) := fun e => h e.2
      rw [ite_eq_right h, ite_eq_right he]
      simp
  change (∑ t, star (environmentFactor p q n (environmentIndex n t) (spectrumIndex n a)) *
    environmentFactor p q n (environmentIndex n t) (spectrumIndex n a')) = _
  simp_rw [hterm]
  by_cases ha : a = a'
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
    simp only [ha, true_and, Fintype.sum_prod_type, ofReal_ite, Complex.ofReal_zero,
      Matrix.diagonal_apply_eq, Equiv.symm_apply_apply]
    have hs (x : Fin n → Bool) :
        (∑ z : Fin n → Bool, if x = w ∧ oddPhase z = b
          then ((noiseWord p x * noiseWord q z : ℝ) : ℂ) else 0) =
          if x = w then ((noiseWord p x * noiseBit (phaseError q n) b : ℝ) : ℂ) else 0 := by
      by_cases hx : x = w
      · have hmul (z : Fin n → Bool) :
            (if oddPhase z = b then (noiseWord p w : ℂ) * noiseWord q z else 0) =
              (noiseWord p w : ℂ) * ((if oddPhase z = b then noiseWord q z else 0 : ℝ) : ℂ) := by
          by_cases hz : oddPhase z = b <;> simp [hz]
        simp only [hx, true_and, ite_true, hmul, ← Finset.mul_sum, ← Complex.ofReal_sum,
          sum_phaseLaw, Complex.ofReal_mul]
      · simp [hx]
    simp_rw [hs]
    simp
  · have hi : (spectrumIndex n) (w,b) ≠ (spectrumIndex n) (w',b') :=
      fun h => ha ((spectrumIndex n).injective h)
    simp [ha, Matrix.diagonal_apply_ne _ hi]

end InfoTheory.PaperProofs.QubitRepetition

run_cmd do
  for result in #[``InfoTheory.PaperProofs.QubitRepetition.repetition_environment_entry,
      ``InfoTheory.PaperProofs.QubitRepetition.repetition_environment_factor,
      ``InfoTheory.PaperProofs.QubitRepetition.repetition_environment_diagonal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
