import InfoTheory.Bridge.Quantum
import InfoTheory.Known.Certificates.QuantumBroadcastCapacity

/-! The diagonal realization and decoder identities for the frozen c-q broadcast problem. -/

open scoped BigOperators Matrix ComplexOrder Kronecker

namespace InfoTheory.QuantumBroadcastAttempt

open InfoTheory.Problems.QuantumBroadcastCapacity Matrix

def diagonalLift {k d₁ d₂ : ℕ} (T : BroadcastChannel (Fin k) (Fin d₁) (Fin d₂))
    (x : Fin k) : DensityMatrix (d₁ * d₂) where
  mat := Matrix.diagonal fun i => (T.trans x (finProdFinEquiv.symm i) : ℂ)
  posSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i =>
    Complex.zero_le_real.mpr (T.nonneg x (finProdFinEquiv.symm i))
  trace_one := by
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum]
    have h := finProdFinEquiv.symm.sum_comp (T.trans x)
    rw [h, T.sum_one, Complex.ofReal_one]

private theorem finProdFinEquiv_index {d₁ d₂ : ℕ} (a : Fin d₁) (b : Fin d₂)
    (h : a.val * d₂ + b.val < d₁ * d₂) :
    (⟨a.val * d₂ + b.val, h⟩ : Fin (d₁ * d₂)) = finProdFinEquiv (a, b) := by
  apply Fin.ext
  change a.val * d₂ + b.val = b.val + d₂ * a.val
  ac_rfl

theorem diagonalLift_partialTraceB {k d₁ d₂ : ℕ}
    (T : BroadcastChannel (Fin k) (Fin d₁) (Fin d₂)) (x : Fin k) :
    @partialTraceB d₁ d₂ (diagonalLift T x).mat =
      Matrix.diagonal fun a => ((∑ b : Fin d₂, T.trans x (a, b) : ℝ) : ℂ) := by
  ext a a'
  simp only [partialTraceB, Matrix.of_apply, finProdFinEquiv_index]
  by_cases h : a = a'
  · subst a'
    simp only [diagonalLift, Matrix.diagonal_apply_eq, Equiv.symm_apply_apply,
      Complex.ofReal_sum]
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.sum_eq_zero
    intro b _
    have hab : finProdFinEquiv (a, b) ≠ finProdFinEquiv (a', b) := by
      exact fun he => h (congrArg Prod.fst (finProdFinEquiv.injective he))
    exact Matrix.diagonal_apply_ne _ hab

theorem diagonalLift_partialTraceA {k d₁ d₂ : ℕ}
    (T : BroadcastChannel (Fin k) (Fin d₁) (Fin d₂)) (x : Fin k) :
    @partialTraceA d₁ d₂ (diagonalLift T x).mat =
      Matrix.diagonal fun b => ((∑ a : Fin d₁, T.trans x (a, b) : ℝ) : ℂ) := by
  ext b b'
  simp only [partialTraceA, Matrix.of_apply, finProdFinEquiv_index]
  by_cases h : b = b'
  · subst b'
    simp only [diagonalLift, Matrix.diagonal_apply_eq, Equiv.symm_apply_apply,
      Complex.ofReal_sum]
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.sum_eq_zero
    intro a _
    have hab : finProdFinEquiv (a, b) ≠ finProdFinEquiv (a, b') := by
      exact fun he => h (congrArg Prod.snd (finProdFinEquiv.injective he))
    exact Matrix.diagonal_apply_ne _ hab

theorem diagonalLift_entropy_one {k d₁ d₂ : ℕ}
    (T : BroadcastChannel (Fin k) (Fin d₁) (Fin d₂)) (x : Fin k) :
    matEntropy (@partialTraceB d₁ d₂ (diagonalLift T x).mat) =
      ∑ a : Fin d₁, negPLogP (∑ b : Fin d₂, T.trans x (a, b)) := by
  rw [diagonalLift_partialTraceB, InfoTheory.Bridge.matEntropy_diag_real]

theorem diagonalLift_entropy_two {k d₁ d₂ : ℕ}
    (T : BroadcastChannel (Fin k) (Fin d₁) (Fin d₂)) (x : Fin k) :
    matEntropy (@partialTraceA d₁ d₂ (diagonalLift T x).mat) =
      ∑ b : Fin d₂, negPLogP (∑ a : Fin d₁, T.trans x (a, b)) := by
  rw [diagonalLift_partialTraceA, InfoTheory.Bridge.matEntropy_diag_real]

/-- A diagonal POVM is the matrix representation of a stochastic decoder. -/
theorem diagonalDecoder_isPOVM {d m : ℕ} (p : Fin d → ProbDist (Fin m)) :
    IsPOVM d m (fun msg => Matrix.diagonal fun y => ((p y).pmf msg : ℂ)) := by
  refine ⟨fun msg => Matrix.posSemidef_diagonal_iff.mpr
    (fun y => Complex.zero_le_real.mpr ((p y).nonneg msg)), ?_⟩
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      ← Complex.ofReal_sum, ProbDist.sum_one, Complex.ofReal_one]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Diagonal entries of an arbitrary POVM form a stochastic decoder. -/
def decoderOfPOVM {d m : ℕ} {Λ : Fin m → Matrix (Fin d) (Fin d) ℂ}
    (h : IsPOVM d m Λ) (y : Fin d) : ProbDist (Fin m) where
  pmf := fun msg => (Λ msg y y).re
  nonneg := fun msg => (Complex.le_def.mp (h.1 msg).diag_nonneg).1
  sum_one := by
    rw [← Complex.re_sum, ← Matrix.sum_apply, h.2, Matrix.one_apply_eq, Complex.one_re]

theorem diagonalDecoder_born {d : ℕ} (Λ : Matrix (Fin d) (Fin d) ℂ)
    (p : Fin d → ℝ) :
    (Λ * Matrix.diagonal fun y => (p y : ℂ)).trace.re =
      ∑ y, (Λ y y).re * p y := by
  simp [Matrix.trace, Matrix.diag, Complex.re_sum, Matrix.mul_diagonal, Complex.mul_re]

/-- The computational basis ordered exactly as in `kronPowerMat`. -/
noncomputable def wordIndex (d : ℕ) : (n : ℕ) → (Fin n → Fin d) ≃ Fin (d ^ n)
  | 0 => Fintype.equivOfCardEq (by simp)
  | n + 1 => (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin d)).symm.trans
      ((Equiv.prodComm _ _).trans
        ((Equiv.prodCongr (wordIndex d n) (Equiv.refl _)).trans finProdFinEquiv))

private theorem wordIndex_succ {d n : ℕ} (y : Fin (n + 1) → Fin d) :
    wordIndex d (n + 1) y =
      finProdFinEquiv (wordIndex d n (fun i => y i.castSucc), y (Fin.last n)) := rfl

theorem kronPowerMat_word_apply {d : ℕ} :
    ∀ (n : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (y z : Fin n → Fin d),
      kronPowerMat n A (wordIndex d n y) (wordIndex d n z) = ∏ i, A i (y i) (z i)
  | 0, _, _, _ => by
      change (1 : ℂ) = ∏ i : Fin 0, _
      simp
  | n + 1, A, y, z => by
      rw [kronPowerMat, wordIndex_succ, wordIndex_succ,
        InfoTheory.Known.Certificates.QuantumCapacitySingleLetter.kronMat_eq_reindex]
      simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply]
      rw [Fin.prod_univ_castSucc, ← kronPowerMat_word_apply n]

theorem kronPowerMat_diagonal_word {d n : ℕ} (p : Fin n → Fin d → ℝ) :
    kronPowerMat n (fun i => Matrix.diagonal fun y => (p i y : ℂ)) =
      Matrix.diagonal (fun w =>
        (((∏ i, p i ((wordIndex d n).symm w i)) : ℝ) : ℂ)) := by
  ext w w'
  obtain ⟨y, rfl⟩ := (wordIndex d n).surjective w
  obtain ⟨z, rfl⟩ := (wordIndex d n).surjective w'
  rw [kronPowerMat_word_apply]
  by_cases hyz : y = z
  · subst z
    simp [Complex.ofReal_prod]
  · rw [Matrix.diagonal_apply_ne _ ((wordIndex d n).injective.ne hyz)]
    have hex : ∃ i, y i ≠ z i := by
      by_contra! h
      exact hyz (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

/-- On product diagonal marginals, every block POVM is the stochastic decoder given
    by its diagonal, in the output-word basis of the frozen tensor product. -/
theorem blockDecoderOfPOVM_born {d m n : ℕ}
    {Λ : Fin m → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (h : IsPOVM (d ^ n) m Λ)
    (p : Fin n → Fin d → ℝ) (msg : Fin m) :
    (Λ msg * kronPowerMat n (fun i => Matrix.diagonal fun y => (p i y : ℂ))).trace.re =
      ∑ y : Fin n → Fin d, (decoderOfPOVM h (wordIndex d n y)).pmf msg *
        ∏ i, p i (y i) := by
  rw [kronPowerMat_diagonal_word, diagonalDecoder_born]
  rw [← (wordIndex d n).sum_comp]
  simp [decoderOfPOVM]

theorem diagonalLift_receiverOne_born {k d₁ d₂ m n : ℕ}
    (T : BroadcastChannel (Fin k) (Fin d₁) (Fin d₂)) (x : Fin n → Fin k)
    {Λ : Fin m → Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ} (h : IsPOVM (d₁ ^ n) m Λ)
    (msg : Fin m) :
    (Λ msg * kronPowerMat n (fun i =>
      @partialTraceB d₁ d₂ (diagonalLift T (x i)).mat)).trace.re =
      ∑ y : Fin n → Fin d₁, (decoderOfPOVM h (wordIndex d₁ n y)).pmf msg *
        ∏ i, ∑ z : Fin d₂, T.trans (x i) (y i, z) := by
  simp only [diagonalLift_partialTraceB]
  exact blockDecoderOfPOVM_born h (fun i a => ∑ b, T.trans (x i) (a, b)) msg

theorem diagonalLift_receiverTwo_born {k d₁ d₂ m n : ℕ}
    (T : BroadcastChannel (Fin k) (Fin d₁) (Fin d₂)) (x : Fin n → Fin k)
    {Λ : Fin m → Matrix (Fin (d₂ ^ n)) (Fin (d₂ ^ n)) ℂ} (h : IsPOVM (d₂ ^ n) m Λ)
    (msg : Fin m) :
    (Λ msg * kronPowerMat n (fun i =>
      @partialTraceA d₁ d₂ (diagonalLift T (x i)).mat)).trace.re =
      ∑ y : Fin n → Fin d₂, (decoderOfPOVM h (wordIndex d₂ n y)).pmf msg *
        ∏ i, ∑ z : Fin d₁, T.trans (x i) (z, y i) := by
  simp only [diagonalLift_partialTraceA]
  exact blockDecoderOfPOVM_born h (fun i b => ∑ a, T.trans (x i) (a, b)) msg

#print axioms diagonalLift_partialTraceB
#print axioms diagonalLift_partialTraceA
#print axioms diagonalLift_entropy_one
#print axioms diagonalLift_entropy_two
#print axioms diagonalDecoder_isPOVM
#print axioms decoderOfPOVM
#print axioms diagonalDecoder_born
#print axioms blockDecoderOfPOVM_born
#print axioms diagonalLift_receiverOne_born
#print axioms diagonalLift_receiverTwo_born

end InfoTheory.QuantumBroadcastAttempt
