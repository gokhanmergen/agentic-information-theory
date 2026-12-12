import InfoTheory.PaperProofs.QubitRepetitionSupport.Entropy
import InfoTheory.Known.Certificates.QuantumCapacitySingleLetter

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.QubitRepetition

open Known.Certificates.QuantumCapacitySingleLetter (kronMat_eq_reindex)

/-- Single-use Kraus labels, ordered as bit flip and phase flip. -/
def krausBits : (Bool × Bool) ≃ Fin 4 :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

/-- Independent bit and phase flips in the computational basis. -/
noncomputable def flipKraus (p q : ℝ) (b : Bool × Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c => ((if finTwoEquiv r = xor b.1 (finTwoEquiv c) then
    Real.sqrt (noiseBit p b.1) * Real.sqrt (noiseBit q b.2) *
      (if b.2 && finTwoEquiv c then -1 else 1)
    else 0 : ℝ) : ℂ)

theorem flipKraus_complete {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (∑ b : Bool × Bool, (flipKraus p q b)ᴴ * flipKraus p q b) = 1 := by
  have hps : (Real.sqrt p : ℂ)^2 = (p : ℂ) := by
    exact_mod_cast Real.sq_sqrt hp
  have hp's : (Real.sqrt (1 - p) : ℂ)^2 = (1 - p : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hp')
  have hqs : (Real.sqrt q : ℂ)^2 = (q : ℂ) := by
    exact_mod_cast Real.sq_sqrt hq
  have hq's : (Real.sqrt (1 - q) : ℂ)^2 = (1 - q : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hq')
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fintype.sum_prod_type, Fintype.sum_bool, flipKraus, noiseBit, finTwoEquiv,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Complex.conj_ofReal] <;> ring_nf <;> simp [hps, hp's, hqs, hq's] <;> ring

/-- A qubit channel with independent bit and phase errors. -/
noncomputable def independentFlipChannel (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) : QuantumChannel 2 2 where
  numKraus := 4
  kraus a := flipKraus p q (krausBits.symm a)
  tracePreserving := by
    rw [← krausBits.sum_comp]
    simpa only [Equiv.symm_apply_apply] using flipKraus_complete hp hp' hq hq'

/-- Computational-basis word indices in Kronecker-product order. -/
def wordIndex : (n : ℕ) → (Fin n → Bool) ≃ Fin (2 ^ n)
  | 0 => (Equiv.equivPUnit _).trans finOneEquiv.symm
  | n + 1 => ((Fin.snocEquiv (fun _ => Bool)).symm.trans (Equiv.prodComm _ _)).trans
      ((Equiv.prodCongr (wordIndex n) finTwoEquiv.symm).trans finProdFinEquiv)

theorem wordIndex_succ (n : ℕ) (w : Fin (n + 1) → Bool) :
    wordIndex (n + 1) w = finProdFinEquiv
      (wordIndex n (fun i => w i.castSucc), finTwoEquiv.symm (w (Fin.last n))) := rfl

/-- Entry of a tensor-product matrix at binary word indices. -/
theorem kronPower_entry : ∀ (n : ℕ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (u v : Fin n → Bool), kronPowerMat n A (wordIndex n u) (wordIndex n v) =
      ∏ i, A i (finTwoEquiv.symm (u i)) (finTwoEquiv.symm (v i))
  | 0, _, _, _ => by simp [kronPowerMat]
  | n + 1, A, u, v => by
    rw [kronPowerMat, wordIndex_succ, wordIndex_succ, kronMat_eq_reindex]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
    rw [kronPower_entry, Fin.prod_univ_castSucc]

theorem flipKraus_entry (p q : ℝ) (b : Bool × Bool) (u v : Bool) :
    flipKraus p q b (finTwoEquiv.symm u) (finTwoEquiv.symm v) =
      ((if u = xor b.1 v then Real.sqrt (noiseBit p b.1) * Real.sqrt (noiseBit q b.2) *
          (if b.2 && v then -1 else 1) else 0 : ℝ) : ℂ) := by
  simp [flipKraus]

/-- Density matrix of the fair mixture of constant computational-basis words. -/
noncomputable def repetitionState (n : ℕ) : DensityMatrix (2 ^ n) where
  mat := Matrix.diagonal fun i => ∑ b : Bool, if i = wordIndex n (fun _ => b) then (1 / 2 : ℂ) else 0
  posSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    apply Finset.sum_nonneg
    intro b _
    split
    · simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
        (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
    · exact le_rfl
  trace_one := by
    rw [Matrix.trace_diagonal, Finset.sum_comm]
    simp

end InfoTheory.PaperProofs.QubitRepetition

run_cmd do
  for result in #[``InfoTheory.PaperProofs.QubitRepetition.flipKraus_complete,
      ``InfoTheory.PaperProofs.QubitRepetition.independentFlipChannel,
      ``InfoTheory.PaperProofs.QubitRepetition.kronPower_entry,
      ``InfoTheory.PaperProofs.QubitRepetition.repetitionState] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
