import InfoTheory.Bridge.Quantum
import InfoTheory.Known.Certificates.PrivateVsQuantumCapacityGap

/-!
# `Q(N) ≤ P(N)` for the Core capacity definitions

For every finite-dimensional channel `N`, the regularised Lloyd–Shor–Devetak quantum capacity
`quantumCapacity N` is at most the regularised Devetak–Cai–Winter–Yeung private capacity
`privateCapacity N`.

Proof: for an `n`-letter input `ρ = ∑ₖ λₖ |vₖ⟩⟨vₖ|` (spectral decomposition), the pure-state
ensemble `{λₖ, |vₖ⟩⟨vₖ|}` has private information
`χ_B - χ_E = S(B̄) - S(Ē) - ∑ₖ λₖ (S(Bₖ) - S(Eₖ)) = I_c(ρ, N^{⊗n})`,
because a pure input has equal channel and complementary output entropies
(`S(MM†) = S(M†M)`, `matEntropy_mul_conjTranspose_eq_conjTranspose_mul`).

This closes the "not certified: `Q ≤ P`" gap recorded for
`InfoTheory.Problems.PrivateVsQuantumCapacityGap`. It does not decide that statement.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.QuantumLePrivateCapacity

open InfoTheory InfoTheory.Bridge Matrix

/-! ### Index bookkeeping for the `n`-fold complementary channel -/

/-- The digit decoding used in `channelPowerCompApply` is Mathlib's `finFunctionFinEquiv.symm`. -/
theorem channelPowerCompApply_apply {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ)
    (ρ : Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ) (a b : Fin (N.numKraus ^ n)) :
    channelPowerCompApply N n ρ a b =
      (kronPowerMat n (fun i => N.kraus (finFunctionFinEquiv.symm a i)) * ρ *
        (kronPowerMat n (fun i => N.kraus (finFunctionFinEquiv.symm b i)))ᴴ).trace := by
  simp only [channelPowerCompApply, Matrix.of_apply]
  rfl

/-! ### Linearity of the `n`-letter channel and its complement -/

theorem channelPowerApply_sum_smul {d₁ d₂ m : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ)
    (c : Fin m → ℂ) (A : Fin m → Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ) :
    channelPowerApply N n (∑ x, c x • A x) = ∑ x, c x • channelPowerApply N n (A x) := by
  unfold channelPowerApply
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  exact Finset.sum_comm

theorem channelPowerCompApply_sum_smul {d₁ d₂ m : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ)
    (c : Fin m → ℂ) (A : Fin m → Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ) :
    channelPowerCompApply N n (∑ x, c x • A x) = ∑ x, c x • channelPowerCompApply N n (A x) := by
  ext a b
  rw [channelPowerCompApply_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, channelPowerCompApply_apply, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul]

/-! ### Pure inputs: channel and complement have equal output entropy -/

theorem channelPowerApply_pure_entropy_eq_comp {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (n : ℕ) (ψ : Fin (d₁ ^ n) → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) :
    matEntropy (channelPowerApply N n (pureState ψ hψ).mat) =
      matEntropy (channelPowerCompApply N n (pureState ψ hψ).mat) := by
  let K : Fin (N.numKraus ^ n) → Matrix (Fin (d₂ ^ n)) (Fin (d₁ ^ n)) ℂ := fun idx =>
    kronPowerMat n (fun i => N.kraus (finFunctionFinEquiv.symm idx i))
  let M : Matrix (Fin (d₂ ^ n)) (Fin (N.numKraus ^ n)) ℂ :=
    Matrix.of fun r idx => (K idx).mulVec ψ r
  have h1 : channelPowerApply N n (pureState ψ hψ).mat = M * Mᴴ := by
    ext r s
    simp only [channelPowerApply, pureState, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, M]
    rw [← (finFunctionFinEquiv (m := N.numKraus) (n := n)).symm.sum_comp]
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum, K]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : channelPowerCompApply N n (pureState ψ hψ).mat = (Mᴴ * M).transpose := by
    ext a b
    rw [channelPowerCompApply_apply]
    simp only [pureState, Matrix.transpose_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, M, K]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, matEntropy_transpose]
  exact matEntropy_mul_conjTranspose_eq_conjTranspose_mul M

/-! ### Spectral ensemble of a density matrix -/

theorem spectral_decomp' {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using h

theorem eigenvectorUnitary_conj_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2)

/-- Column `k` of the eigenvector unitary. -/
noncomputable def eigVec {d : ℕ} (ρ : DensityMatrix d) (k : Fin d) : Fin d → ℂ :=
  fun i => (ρ.posSemidef.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) i k

theorem eigVec_norm {d : ℕ} (ρ : DensityMatrix d) (k : Fin d) :
    ∑ i, ‖eigVec ρ k i‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (eigenvectorUnitary_conj_mul ρ.posSemidef.isHermitian) k) k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have h' : ((∑ i, ‖eigVec ρ k i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eigVec]
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast h'

/-- The eigenvalue distribution of a density matrix. -/
noncomputable def eigDist {d : ℕ} (ρ : DensityMatrix d) : ProbDist (Fin d) where
  pmf k := ρ.posSemidef.isHermitian.eigenvalues k
  nonneg k := ρ.posSemidef.eigenvalues_nonneg k
  sum_one := by
    have h := ρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
    rw [ρ.trace_one] at h
    have h2 : ((∑ k, ρ.posSemidef.isHermitian.eigenvalues k : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum]; exact h.symm
    exact_mod_cast h2

/-- `ρ = ∑ₖ λₖ |vₖ⟩⟨vₖ|`. -/
theorem density_eq_sum_pure {d : ℕ} (ρ : DensityMatrix d) :
    ρ.mat = ∑ k, ((eigDist ρ).pmf k : ℂ) • (pureState (eigVec ρ k) (eigVec_norm ρ k)).mat := by
  conv_lhs => rw [spectral_decomp' ρ.posSemidef.isHermitian]
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.smul_apply, pureState, Matrix.of_apply, smul_eq_mul, eigDist,
    eigVec, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun k _ => by ring

/-! ### The coherent information is a private-information value -/

theorem coherentInfo_mem_privateSet {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ)
    (hn : 0 < n) (ρ : DensityMatrix (d₁ ^ n)) :
    coherentInfoN N n ρ / (n : ℝ) ∈
      { r : ℝ | ∃ (n m : ℕ) (P : ProbDist (Fin m)) (σ : Fin m → DensityMatrix (d₁ ^ n)),
        0 < n ∧
        let avgB := ∑ x : Fin m, (P.pmf x : ℂ) • channelPowerApply N n (σ x).mat
        let avgE := ∑ x : Fin m, (P.pmf x : ℂ) • channelPowerCompApply N n (σ x).mat
        let chiB := matEntropy avgB -
          ∑ x : Fin m, P.pmf x * matEntropy (channelPowerApply N n (σ x).mat)
        let chiE := matEntropy avgE -
          ∑ x : Fin m, P.pmf x * matEntropy (channelPowerCompApply N n (σ x).mat)
        r = (chiB - chiE) / (n : ℝ) } := by
  refine ⟨n, d₁ ^ n, eigDist ρ, fun k => pureState (eigVec ρ k) (eigVec_norm ρ k), hn, ?_⟩
  simp only
  rw [← channelPowerApply_sum_smul, ← channelPowerCompApply_sum_smul, ← density_eq_sum_pure]
  have hpure : ∀ k, matEntropy (channelPowerApply N n
      (pureState (eigVec ρ k) (eigVec_norm ρ k)).mat) =
      matEntropy (channelPowerCompApply N n (pureState (eigVec ρ k) (eigVec_norm ρ k)).mat) :=
    fun k => channelPowerApply_pure_entropy_eq_comp N n _ _
  simp_rw [hpure]
  unfold coherentInfoN
  ring

/-! ### Main theorem -/

/-- **`Q(N) ≤ P(N)`** for every finite-dimensional channel, with the regularised Core
definitions `quantumCapacity` and `privateCapacity`. -/
theorem quantumCapacity_le_privateCapacity {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) :
    quantumCapacity N ≤ privateCapacity N := by
  have hP0 : 0 ≤ privateCapacity N := InfoTheory.Bridge.privateCapacity_nonneg N
  have hbdd := InfoTheory.Known.Certificates.PrivateVsQuantumCapacityGap.privateCapacity_bddAbove N
  have hreg : ∀ n, 0 < n → coherentInfoRegN N n ≤ privateCapacity N := by
    intro n hn
    unfold coherentInfoRegN
    by_cases hne : { r : ℝ | ∃ ρ : DensityMatrix (d₁ ^ n), r = coherentInfoN N n ρ / (n : ℝ) }.Nonempty
    · refine csSup_le hne ?_
      rintro r ⟨ρ, rfl⟩
      unfold privateCapacity
      exact le_csSup hbdd (coherentInfo_mem_privateSet N n hn ρ)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact hP0
  unfold quantumCapacity
  refine csSup_le ⟨coherentInfoRegN N 1, 1, Nat.one_pos, rfl⟩ ?_
  rintro r ⟨n, hn, rfl⟩
  exact hreg n hn

/-- Corollary for the open problem: a witness `N` of the frozen statement has
`Q(N) = 0 < P(N)`, and conversely every qubit channel satisfies `0 ≤ Q(N) ≤ P(N)`.
In particular the statement is equivalent to the existence of a qubit channel with
`Q(N) = 0` and `P(N) ≠ 0`. -/
theorem statement_iff_ne :
    InfoTheory.Problems.PrivateVsQuantumCapacityGap.Statement ↔
      ∃ N : QuantumChannel 2 2, quantumCapacity N = 0 ∧ privateCapacity N ≠ 0 := by
  constructor
  · rintro ⟨N, hQ, hP⟩
    exact ⟨N, hQ, ne_of_gt hP⟩
  · rintro ⟨N, hQ, hP⟩
    refine ⟨N, hQ, lt_of_le_of_ne ?_ (Ne.symm hP)⟩
    have h := quantumCapacity_le_privateCapacity N
    rwa [hQ] at h

end InfoTheory.PaperProofs.QuantumLePrivateCapacity

run_cmd do
  for result in #[``InfoTheory.PaperProofs.QuantumLePrivateCapacity.quantumCapacity_le_privateCapacity,
      ``InfoTheory.PaperProofs.QuantumLePrivateCapacity.statement_iff_ne] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
