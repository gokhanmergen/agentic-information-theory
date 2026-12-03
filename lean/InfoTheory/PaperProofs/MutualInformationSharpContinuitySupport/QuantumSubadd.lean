import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.QuantumBlock

/-!
# Quantum toolkit for the exact quantum extremizers (Theorem 4(3))

* Spectral toolkit in coordinates (`eU`, `eU_conj_mul`, `spectral_eq`).
* Index lemmas for `Fin (m * n)` (`finProdFinEquiv`), entries of `kronMat`, and the partial
  traces of `(U ⊗ V)† ρ (U ⊗ V)`.
* Schur concavity with its equality case: `S(N) ≤ ∑ᵢ η(Nᵢᵢ)`, equality only for diagonal `N`.
* **Subadditivity with equality**: `S(AB) ≤ S(A) + S(B)`, and equality forces
  `ρ_AB = ρ_A ⊗ ρ_B`; equivalently `I(A;B) ≥ 0`, and `I(A;B) = 0` iff `ρ` is a product.
  Route: measure `ρ_AB` in the product eigenbasis of `ρ_A ⊗ ρ_B`; the outcome distribution `r`
  has marginals the spectra of `ρ_A, ρ_B`, `S(AB) ≤ H(r)` (Schur), and `H(r) ≤ H(r_A) + H(r_B)`
  (classical subadditivity).
* Maximal entropy: `S(ρ) = log₂ d` forces `ρ = I/d`.
* Trace distance against a test projection: `T(ρ, σ) ≥ Re tr X(ρ - σ)` for `0 ⪯ X ⪯ I`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

section Spectral

variable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}

/-- The unitary of eigenvectors of a Hermitian matrix, as a plain matrix. -/
noncomputable def eU (hM : M.IsHermitian) : Matrix (Fin n) (Fin n) ℂ :=
  (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)

lemma eU_conj_mul (hM : M.IsHermitian) : (eU hM)ᴴ * eU hM = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2

lemma eU_mul_conj (hM : M.IsHermitian) : eU hM * (eU hM)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2

lemma spectral_eq (hM : M.IsHermitian) :
    M = eU hM * Matrix.diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ)) * (eU hM)ᴴ := by
  conv_lhs => rw [hM.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma eU_conj_spectral (hM : M.IsHermitian) :
    (eU hM)ᴴ * M * eU hM = Matrix.diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ)) := by
  have h := spectral_eq hM
  have hU := eU_conj_mul hM
  generalize eU hM = U at h hU ⊢
  generalize Matrix.diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ)) = D at h ⊢
  rw [h]
  calc Uᴴ * (U * D * Uᴴ) * U = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = D := by rw [hU, Matrix.one_mul, Matrix.mul_one]

end Spectral

section Index

variable {m n : ℕ}

lemma fpf_val (a : Fin m) (b : Fin n) : (finProdFinEquiv (a, b)).1 = a.1 * n + b.1 := by
  simp [finProdFinEquiv]; ring

lemma idx_eq2 (a : Fin m) (b : Fin n) (h : a.1 * n + b.1 < m * n) :
    (⟨a.1 * n + b.1, h⟩ : Fin (m * n)) = finProdFinEquiv (a, b) := by
  ext; rw [fpf_val]

lemma sum_fin_mul_eq {R : Type*} [AddCommMonoid R] (f : Fin (m * n) → R) :
    ∑ i, f i = ∑ a : Fin m, ∑ b : Fin n, f (finProdFinEquiv (a, b)) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]

lemma kron_pair (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (a a' : Fin m) (b b' : Fin n) :
    kronMat A B (finProdFinEquiv (a, b)) (finProdFinEquiv (a', b')) = A a a' * B b b' := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) b.2
  simp only [kronMat, Matrix.of_apply]
  congr 1
  · congr 1 <;> ext <;> simp only [fpf_val] <;> rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn,
      Nat.div_eq_of_lt (by omega)] <;> simp
  · congr 1 <;> ext <;> simp only [fpf_val] <;> rw [Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]

lemma ptB_pair (M : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) (a₁ a₂ : Fin m) :
    partialTraceB (dA := m) (dB := n) M a₁ a₂ =
      ∑ b, M (finProdFinEquiv (a₁, b)) (finProdFinEquiv (a₂, b)) := by
  simp only [partialTraceB, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [idx_eq2, idx_eq2]

lemma ptA_pair (M : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) (b₁ b₂ : Fin n) :
    partialTraceA (dA := m) (dB := n) M b₁ b₂ =
      ∑ a, M (finProdFinEquiv (a, b₁)) (finProdFinEquiv (a, b₂)) := by
  simp only [partialTraceA, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [idx_eq2, idx_eq2]

lemma mul_pair (M N : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) (i j : Fin (m * n)) :
    (M * N) i j = ∑ x : Fin m, ∑ y : Fin n,
      M i (finProdFinEquiv (x, y)) * N (finProdFinEquiv (x, y)) j := by
  rw [Matrix.mul_apply, sum_fin_mul_eq]

lemma eq_of_trace_mul {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℂ}
    (h : ∀ X : Matrix (Fin k) (Fin k) ℂ, (X * A).trace = (X * B).trace) : A = B := by
  ext i j
  have := h (Matrix.single j i 1)
  simpa [Matrix.trace_single_mul] using this

/-- `tr((X ⊗ I) ρ) = tr(X tr_B ρ)`. -/
lemma trace_kron_one_mul (X : Matrix (Fin m) (Fin m) ℂ)
    (ρ : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) :
    (kronMat X (1 : Matrix (Fin n) (Fin n) ℂ) * ρ).trace =
      (X * partialTraceB (dA := m) (dB := n) ρ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptB_pair]
  rw [sum_fin_mul_eq]
  simp_rw [sum_fin_mul_eq (fun j => kronMat X 1 _ j * ρ j _), kron_pair, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- `tr((I ⊗ Y) ρ) = tr(Y tr_A ρ)`. -/
lemma trace_one_kron_mul (Y : Matrix (Fin n) (Fin n) ℂ)
    (ρ : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) :
    (kronMat (1 : Matrix (Fin m) (Fin m) ℂ) Y * ρ).trace =
      (Y * partialTraceA (dA := m) (dB := n) ρ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptA_pair]
  rw [sum_fin_mul_eq]
  simp_rw [sum_fin_mul_eq (fun j => kronMat 1 Y _ j * ρ j _), kron_pair, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.mul_sum]
  calc _ = ∑ x : Fin m, ∑ x₁ : Fin n, ∑ x₃ : Fin n,
        Y x₁ x₃ * ρ (finProdFinEquiv (x, x₃)) (finProdFinEquiv (x, x₁)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₃ _ => ?_
        simp
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- `tr_B((U ⊗ V)† ρ (U ⊗ V)) = U† (tr_B ρ) U` for `V V† = 1`. -/
lemma ptB_kron_conj (U : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V * Vᴴ = 1) (ρ : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) :
    partialTraceB (dA := m) (dB := n) ((kronMat U V)ᴴ * ρ * kronMat U V) =
      Uᴴ * partialTraceB (dA := m) (dB := n) ρ * U := by
  apply eq_of_trace_mul
  intro X
  set W := kronMat U V
  calc (X * partialTraceB (dA := m) (dB := n) (Wᴴ * ρ * W)).trace
      = (kronMat X 1 * (Wᴴ * ρ * W)).trace := (trace_kron_one_mul _ _).symm
    _ = (W * kronMat X 1 * Wᴴ * ρ).trace := by
        rw [show W * kronMat X 1 * Wᴴ * ρ = W * (kronMat X 1 * Wᴴ * ρ) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm W]
        simp only [Matrix.mul_assoc]
    _ = (kronMat (U * X * Uᴴ) (1 : Matrix (Fin n) (Fin n) ℂ) * ρ).trace := by
        rw [kronMat_conjTranspose, kronMat_mul, kronMat_mul, Matrix.mul_one, hV]
    _ = (U * X * Uᴴ * partialTraceB (dA := m) (dB := n) ρ).trace := trace_kron_one_mul _ _
    _ = (X * (Uᴴ * partialTraceB (dA := m) (dB := n) ρ * U)).trace := by
        rw [show U * X * Uᴴ * partialTraceB (dA := m) (dB := n) ρ =
          U * (X * Uᴴ * partialTraceB (dA := m) (dB := n) ρ) by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm U]
        simp only [Matrix.mul_assoc]

/-- `tr_A((U ⊗ V)† ρ (U ⊗ V)) = V† (tr_A ρ) V` for `U U† = 1`. -/
lemma ptA_kron_conj (U : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hU : U * Uᴴ = 1) (ρ : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) :
    partialTraceA (dA := m) (dB := n) ((kronMat U V)ᴴ * ρ * kronMat U V) =
      Vᴴ * partialTraceA (dA := m) (dB := n) ρ * V := by
  apply eq_of_trace_mul
  intro Y
  set W := kronMat U V
  calc (Y * partialTraceA (dA := m) (dB := n) (Wᴴ * ρ * W)).trace
      = (kronMat 1 Y * (Wᴴ * ρ * W)).trace := (trace_one_kron_mul _ _).symm
    _ = (W * kronMat 1 Y * Wᴴ * ρ).trace := by
        rw [show W * kronMat 1 Y * Wᴴ * ρ = W * (kronMat 1 Y * Wᴴ * ρ) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm W]
        simp only [Matrix.mul_assoc]
    _ = (kronMat (1 : Matrix (Fin m) (Fin m) ℂ) (V * Y * Vᴴ) * ρ).trace := by
        rw [kronMat_conjTranspose, kronMat_mul, kronMat_mul, Matrix.mul_one, hU]
    _ = (V * Y * Vᴴ * partialTraceA (dA := m) (dB := n) ρ).trace := trace_one_kron_mul _ _
    _ = (Y * (Vᴴ * partialTraceA (dA := m) (dB := n) ρ * V)).trace := by
        rw [show V * Y * Vᴴ * partialTraceA (dA := m) (dB := n) ρ =
          V * (Y * Vᴴ * partialTraceA (dA := m) (dB := n) ρ) by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm V]
        simp only [Matrix.mul_assoc]

end Index

section Schur

variable {n : ℕ} {N : Matrix (Fin n) (Fin n) ℂ}

lemma herm_diag_real (hN : N.IsHermitian) (i : Fin n) : (((N i i).re : ℝ) : ℂ) = N i i := by
  have h := congrFun (congrFun hN.eq i) i
  rw [Matrix.conjTranspose_apply] at h
  have him : (N i i).im = 0 := by
    have := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at this
    linarith
  apply Complex.ext <;> simp [him]

lemma eU_apply_mul_conj (hN : N.IsHermitian) (i k : Fin n) :
    ∑ j, eU hN i j * star (eU hN k j) = if i = k then 1 else 0 := by
  have := congrFun (congrFun (eU_mul_conj hN) i) k
  rw [Matrix.mul_apply] at this
  simpa [Matrix.one_apply, Matrix.conjTranspose_apply] using this

lemma entry_eq_sum (hN : N.IsHermitian) (i k : Fin n) :
    N i k = ∑ j, eU hN i j * ((hN.eigenvalues j : ℝ) : ℂ) * star (eU hN k j) := by
  conv_lhs => rw [spectral_eq hN]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Weights `wᵢⱼ = |Uᵢⱼ|²`. -/
noncomputable def schurW (hN : N.IsHermitian) (i j : Fin n) : ℝ := ‖eU hN i j‖ ^ 2

lemma schurW_nonneg (hN : N.IsHermitian) (i j : Fin n) : 0 ≤ schurW hN i j := by
  unfold schurW; positivity

lemma normSq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma schurW_row (hN : N.IsHermitian) (i : Fin n) : ∑ j, schurW hN i j = 1 := by
  have h := eU_apply_mul_conj hN i i
  simp only [↓reduceIte] at h
  have : ((∑ j, schurW hN i j : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← h]
    exact Finset.sum_congr rfl fun j _ => normSq_eq_mul_star _
  exact_mod_cast this

lemma schurW_col (hN : N.IsHermitian) (j : Fin n) : ∑ i, schurW hN i j = 1 := by
  have h := congrFun (congrFun (eU_conj_mul hN) j) j
  rw [Matrix.mul_apply] at h
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have : ((∑ i, schurW hN i j : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [schurW, normSq_eq_mul_star, mul_comm]
  exact_mod_cast this

lemma diag_re_eq (hN : N.IsHermitian) (i : Fin n) :
    (N i i).re = ∑ j, schurW hN i j * hN.eigenvalues j := by
  have h := entry_eq_sum hN i i
  have : ((∑ j, schurW hN i j * hN.eigenvalues j : ℝ) : ℂ) = N i i := by
    rw [h, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul, schurW, normSq_eq_mul_star]
    ring
  rw [← this, Complex.ofReal_re]

/-- **Schur concavity**: the diagonal of `N ⪰ 0` has at least the entropy of its spectrum. -/
lemma schur_le (hN : N.IsHermitian) (hpos : ∀ j, 0 ≤ hN.eigenvalues j) :
    ∑ j, negPLogP (hN.eigenvalues j) ≤ ∑ i, negPLogP ((N i i).re) := by
  have key : ∀ i, ∑ j, schurW hN i j * negPLogP (hN.eigenvalues j) ≤ negPLogP ((N i i).re) := by
    intro i
    rw [diag_re_eq hN i]
    have := nplp_concave.le_map_sum (t := Finset.univ) (w := schurW hN i)
      (p := hN.eigenvalues) (fun j _ => schurW_nonneg hN i j) (by rw [schurW_row])
      (fun j _ => Set.mem_Ici.mpr (hpos j))
    simpa [smul_eq_mul] using this
  calc ∑ j, negPLogP (hN.eigenvalues j)
      = ∑ i, ∑ j, schurW hN i j * negPLogP (hN.eigenvalues j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, schurW_col, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => key i

/-- **Equality in Schur concavity** forces `N` to be diagonal. -/
lemma schur_eq_diag (hN : N.IsHermitian) (hpos : ∀ j, 0 ≤ hN.eigenvalues j)
    (h : ∑ j, negPLogP (hN.eigenvalues j) = ∑ i, negPLogP ((N i i).re)) {i k : Fin n}
    (hik : i ≠ k) : N i k = 0 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ i, ∑ j, schurW hN i j * negPLogP (hN.eigenvalues j) ≤ negPLogP ((N i i).re) := by
    intro i
    rw [diag_re_eq hN i]
    have := nplp_concave.le_map_sum (t := Finset.univ) (w := schurW hN i)
      (p := hN.eigenvalues) (fun j _ => schurW_nonneg hN i j) (by rw [schurW_row])
      (fun j _ => Set.mem_Ici.mpr (hpos j))
    simpa [smul_eq_mul] using this
  have hsum : ∑ j, negPLogP (hN.eigenvalues j) =
      ∑ i, ∑ j, schurW hN i j * negPLogP (hN.eigenvalues j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, schurW_col, one_mul]
  -- each Jensen gap vanishes
  have hgap : ∀ i, ∑ j, schurW hN i j * negPLogP (hN.eigenvalues j) = negPLogP ((N i i).re) := by
    have h0 : ∑ i, (negPLogP ((N i i).re) - ∑ j, schurW hN i j * negPLogP (hN.eigenvalues j)) = 0 := by
      rw [Finset.sum_sub_distrib, ← hsum, h, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (key i))).mp h0
    intro i
    linarith [this i (Finset.mem_univ _)]
  -- strict concavity: equal eigenvalues on the support of row `i`
  have hrow : ∀ j j', schurW hN i j ≠ 0 → schurW hN i j' ≠ 0 →
      hN.eigenvalues j = hN.eigenvalues j' := by
    intro j j' hj hj'
    have heq : Real.negMulLog (∑ j, schurW hN i j • hN.eigenvalues j) =
        ∑ j, schurW hN i j • Real.negMulLog (hN.eigenvalues j) := by
      have hg := hgap i
      rw [diag_re_eq hN i] at hg
      have hm : 0 ≤ ∑ j, schurW hN i j * hN.eigenvalues j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (schurW_nonneg hN i j) (hpos j)
      rw [Known.negPLogP_eq_negMulLog hm] at hg
      simp_rw [Known.negPLogP_eq_negMulLog (hpos _)] at hg
      simp only [smul_eq_mul]
      have : ∑ j, schurW hN i j * (Real.negMulLog (hN.eigenvalues j) / Real.log 2) =
          (∑ j, schurW hN i j * Real.negMulLog (hN.eigenvalues j)) / Real.log 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this] at hg
      field_simp at hg
      linarith
    exact (Real.strictConcaveOn_negMulLog.map_sum_eq_iff_of_nonneg (t := Finset.univ)
      (fun j _ => schurW_nonneg hN i j) (schurW_row hN i)
      (fun j _ => Set.mem_Ici.mpr (hpos j))).mp heq (Finset.mem_univ j) hj
      (Finset.mem_univ j') hj'
  -- pick a support point of row `i`
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, schurW hN i j₀ ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have := schurW_row hN i
    simp [hcon] at this
  have hconst : ∀ j, eU hN i j * ((hN.eigenvalues j : ℝ) : ℂ) =
      eU hN i j * ((hN.eigenvalues j₀ : ℝ) : ℂ) := by
    intro j
    by_cases hj : eU hN i j = 0
    · simp [hj]
    · have : schurW hN i j ≠ 0 := by unfold schurW; positivity
      rw [hrow j j₀ this hj₀]
  rw [entry_eq_sum hN i k]
  simp_rw [hconst]
  have : ∑ j, eU hN i j * ((hN.eigenvalues j₀ : ℝ) : ℂ) * star (eU hN k j) =
      ((hN.eigenvalues j₀ : ℝ) : ℂ) * ∑ j, eU hN i j * star (eU hN k j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, eU_apply_mul_conj]
  simp [hik]

end Schur

section Subadd

variable {dA dB : ℕ}

lemma matEntropy_herm_eq {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} (hM : M.IsHermitian) :
    matEntropy M = ∑ i, negPLogP (hM.eigenvalues i) := by
  simp only [matEntropy, hM, ↓reduceDIte]

lemma diag_re_nonneg {k : ℕ} {N : Matrix (Fin k) (Fin k) ℂ} (hN : N.PosSemidef) (i : Fin k) :
    0 ≤ (N i i).re := (Complex.nonneg_iff.mp hN.diag_nonneg).1

/-- The product eigenbasis unitary `W = U_A ⊗ U_B` of `ρ_A ⊗ ρ_B`. -/
lemma kron_unitary {U : Matrix (Fin dA) (Fin dA) ℂ} {V : Matrix (Fin dB) (Fin dB) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (kronMat U V)ᴴ * kronMat U V = 1 := by
  rw [kronMat_conjTranspose, kronMat_mul, hU, hV, kronMat_one]

lemma kron_unitary' {U : Matrix (Fin dA) (Fin dA) ℂ} {V : Matrix (Fin dB) (Fin dB) ℂ}
    (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) : kronMat U V * (kronMat U V)ᴴ = 1 := by
  rw [kronMat_conjTranspose, kronMat_mul, hU, hV, kronMat_one]

/-- **Subadditivity of von Neumann entropy, with its equality case.** -/
theorem subadd_with_eq (ρ : DensityMatrix (dA * dB)) :
    vonNeumannEntropy ρ ≤ matEntropy (partialTraceB (dA := dA) (dB := dB) ρ.mat) +
        matEntropy (partialTraceA (dA := dA) (dB := dB) ρ.mat) ∧
      (vonNeumannEntropy ρ = matEntropy (partialTraceB (dA := dA) (dB := dB) ρ.mat) +
          matEntropy (partialTraceA (dA := dA) (dB := dB) ρ.mat) →
        ρ.mat = kronMat (partialTraceB (dA := dA) (dB := dB) ρ.mat)
          (partialTraceA (dA := dA) (dB := dB) ρ.mat)) := by
  set R := ρ.mat with hRdef
  have hR : R.PosSemidef := ρ.posSemidef
  have hA : (partialTraceB (dA := dA) (dB := dB) R).IsHermitian :=
    partialTraceB_isHermitian hR.isHermitian
  have hB : (partialTraceA (dA := dA) (dB := dB) R).IsHermitian :=
    partialTraceA_isHermitian hR.isHermitian
  set U := eU hA
  set V := eU hB
  set W := kronMat U V with hWdef
  have hWW : Wᴴ * W = 1 := kron_unitary (eU_conj_mul hA) (eU_conj_mul hB)
  have hWW' : W * Wᴴ = 1 := kron_unitary' (eU_mul_conj hA) (eU_mul_conj hB)
  set N := Wᴴ * R * W with hNdef
  have hNpsd : N.PosSemidef := hR.conjTranspose_mul_mul_same W
  have hN : N.IsHermitian := hNpsd.isHermitian
  have hSN : matEntropy N = matEntropy R := by
    have := matEntropy_unitary_conj Wᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hWW') R
    rwa [Matrix.conjTranspose_conjTranspose] at this
  have hptB : partialTraceB (dA := dA) (dB := dB) N =
      Matrix.diagonal (fun a => ((hA.eigenvalues a : ℝ) : ℂ)) := by
    rw [hNdef, hWdef, ptB_kron_conj U V (eU_mul_conj hB), eU_conj_spectral hA]
  have hptA : partialTraceA (dA := dA) (dB := dB) N =
      Matrix.diagonal (fun b => ((hB.eigenvalues b : ℝ) : ℂ)) := by
    rw [hNdef, hWdef, ptA_kron_conj U V (eU_mul_conj hA), eU_conj_spectral hB]
  have htrN : N.trace = 1 := by
    rw [hNdef, Matrix.trace_mul_cycle, hWW', Matrix.one_mul]
    exact ρ.trace_one
  -- the measured distribution
  let r : ProbDist (Fin dA × Fin dB) :=
    { pmf := fun p => (N (finProdFinEquiv p) (finProdFinEquiv p)).re
      nonneg := fun p => diag_re_nonneg hNpsd _
      sum_one := by
        have h := congrArg Complex.re htrN
        rw [Matrix.trace, Complex.re_sum, sum_fin_mul_eq] at h
        rw [Fintype.sum_prod_type]
        simpa using h }
  have hfst : ∀ a, r.fst.pmf a = hA.eigenvalues a := by
    intro a
    have h := congrFun (congrFun hptB a) a
    rw [ptB_pair, Matrix.diagonal_apply_eq] at h
    have := congrArg Complex.re h
    rw [Complex.re_sum, Complex.ofReal_re] at this
    exact this
  have hsnd : ∀ b, r.snd.pmf b = hB.eigenvalues b := by
    intro b
    have h := congrFun (congrFun hptA b) b
    rw [ptA_pair, Matrix.diagonal_apply_eq] at h
    have := congrArg Complex.re h
    rw [Complex.re_sum, Complex.ofReal_re] at this
    exact this
  have hHfst : shannonEntropy r.fst = matEntropy (partialTraceB (dA := dA) (dB := dB) R) := by
    rw [matEntropy_herm_eq hA, shannonEntropy]
    exact Finset.sum_congr rfl fun a _ => by rw [hfst]
  have hHsnd : shannonEntropy r.snd = matEntropy (partialTraceA (dA := dA) (dB := dB) R) := by
    rw [matEntropy_herm_eq hB, shannonEntropy]
    exact Finset.sum_congr rfl fun b _ => by rw [hsnd]
  have hHr : shannonEntropy r = ∑ i, negPLogP ((N i i).re) := by
    rw [shannonEntropy, sum_fin_mul_eq, Fintype.sum_prod_type]
  have hS : vonNeumannEntropy ρ = ∑ j, negPLogP (hN.eigenvalues j) := by
    rw [← matEntropy_eq_vonNeumannEntropy, ← hRdef, ← hSN, matEntropy_herm_eq hN]
  have hschur := schur_le hN (fun j => hNpsd.eigenvalues_nonneg j)
  have hmi := mutualInfo_nonneg r
  unfold mutualInfo at hmi
  refine ⟨by rw [hS, ← hHfst, ← hHsnd]; linarith, fun heq => ?_⟩
  rw [hS, ← hHfst, ← hHsnd] at heq
  have hsch_eq : ∑ j, negPLogP (hN.eigenvalues j) = ∑ i, negPLogP ((N i i).re) := by
    linarith
  have hmi0 : mutualInfo r = 0 := by unfold mutualInfo; linarith
  have hind := (mutualInfo_eq_zero_iff_indep r).mp hmi0
  -- `N` is the diagonal product matrix
  have hNkron : N = kronMat (Matrix.diagonal (fun a => ((hA.eigenvalues a : ℝ) : ℂ)))
      (Matrix.diagonal (fun b => ((hB.eigenvalues b : ℝ) : ℂ))) := by
    ext i j
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨a', b'⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [kron_pair]
    by_cases hab : (a, b) = (a', b')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← herm_diag_real hN]
      have := congrArg (fun P : ProbDist (Fin dA × Fin dB) => P.pmf (a, b)) hind
      simp only [ProbDist.prod] at this
      change r.pmf (a, b) = _ at this
      rw [show (N (finProdFinEquiv (a, b)) (finProdFinEquiv (a, b))).re = r.pmf (a, b) from rfl,
        this, hfst, hsnd]
      push_cast; ring
    · have hne : finProdFinEquiv (a, b) ≠ finProdFinEquiv (a', b') :=
        fun h => hab (finProdFinEquiv.injective h)
      rw [schur_eq_diag hN (fun j => hNpsd.eigenvalues_nonneg j) hsch_eq hne]
      by_cases ha : a = a'
      · subst ha
        have hb : b ≠ b' := fun h => hab (by rw [h])
        rw [Matrix.diagonal_apply_ne _ hb, mul_zero]
      · rw [Matrix.diagonal_apply_ne _ ha, zero_mul]
  -- conjugate back
  have hRW : R = W * N * Wᴴ := by
    rw [hNdef]
    calc R = (W * Wᴴ) * R * (W * Wᴴ) := by rw [hWW', Matrix.one_mul, Matrix.mul_one]
      _ = W * (Wᴴ * R * W) * Wᴴ := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [hRW, hNkron, hWdef, kronMat_conjTranspose, kronMat_mul, kronMat_mul]
  rw [← spectral_eq hA, ← spectral_eq hB]

/-- `I(A;B)_ρ ≥ 0`. -/
theorem qMI_nonneg (ρ : DensityMatrix (dA * dB)) : 0 ≤ qMutualInfo dA dB ρ := by
  unfold qMutualInfo
  linarith [(subadd_with_eq ρ).1]

/-- `I(A;B)_ρ = 0` forces `ρ_AB = ρ_A ⊗ ρ_B`. -/
theorem eq_kron_of_qMI_eq_zero (ρ : DensityMatrix (dA * dB)) (h : qMutualInfo dA dB ρ = 0) :
    ρ.mat = kronMat (partialTraceB (dA := dA) (dB := dB) ρ.mat)
      (partialTraceA (dA := dA) (dB := dB) ρ.mat) := by
  unfold qMutualInfo at h
  exact (subadd_with_eq ρ).2 (by linarith)

end Subadd

section MaxEnt

variable {d : ℕ}

lemma sum_eigenvalues_re {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} (hM : M.IsHermitian) :
    ∑ i, hM.eigenvalues i = (M.trace).re := by
  have := congrArg Complex.re hM.trace_eq_sum_eigenvalues
  rw [Complex.re_sum] at this
  rw [this]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- **Maximal entropy forces the maximally mixed state**: if `M ⪰ 0`, `tr M = 1` and
`S(M) = log₂ d`, then `M = I/d`. -/
theorem eq_maxMixed_of_entropy {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef)
    (htr : M.trace = 1) (hS : matEntropy M = log2 d) :
    M = (((1 : ℝ) / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hH := hM.isHermitian
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp [Matrix.trace] at htr
    · exact h
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hsum : ∑ i, hH.eigenvalues i = 1 := by rw [sum_eigenvalues_re, htr, Complex.one_re]
  have hpos := hM.eigenvalues_nonneg
  rw [matEntropy_herm_eq hH] at hS
  -- Jensen with uniform weights, in `negMulLog` form
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : Real.negMulLog (∑ i : Fin d, (1 / (d : ℝ)) • hH.eigenvalues i) =
      ∑ i : Fin d, (1 / (d : ℝ)) • Real.negMulLog (hH.eigenvalues i) := by
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one]
    simp_rw [Known.negPLogP_eq_negMulLog (hpos _)] at hS
    rw [← Finset.sum_div] at hS
    have h1 : ∑ i, Real.negMulLog (hH.eigenvalues i) = Real.log d := by
      unfold log2 at hS; field_simp at hS; linarith
    rw [h1, Real.negMulLog, one_div, Real.log_inv]
    field_simp
  have hall := (Real.strictConcaveOn_negMulLog.map_sum_eq_iff_of_pos (t := Finset.univ)
    (w := fun _ => 1 / (d : ℝ)) (fun _ _ => by positivity)
    (by simp [Finset.card_univ]; field_simp) (fun i _ => Set.mem_Ici.mpr (hpos i))).mp heq
  have hconst : ∀ i, hH.eigenvalues i = 1 / d := by
    intro i
    have : ∀ j, hH.eigenvalues j = hH.eigenvalues i :=
      fun j => hall (Finset.mem_univ j) (Finset.mem_univ i)
    have h2 : ∑ j : Fin d, hH.eigenvalues j = d * hH.eigenvalues i := by
      simp [this]
    rw [hsum] at h2
    field_simp; linarith
  rw [spectral_eq hH]
  have : Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) =
      (((1 : ℝ) / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hconst]
    · simp [hij]
  rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, eU_mul_conj]

end MaxEnt

section TestBound

variable {n : ℕ}

/-- **Trace distance dominates every test**: for `0 ⪯ X ⪯ I`, `Re tr X(ρ - σ) ≤ T(ρ, σ)`. -/
theorem trace_test_le_traceDistance (ρ σ : DensityMatrix n) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.PosSemidef) (hIX : (1 - X).PosSemidef) :
    (X * (ρ.mat - σ.mat)).trace.re ≤ traceDistance ρ σ := by
  have hA : (ρ.mat - σ.mat).IsHermitian := ρ.posSemidef.isHermitian.sub σ.posSemidef.isHermitian
  have hTD : traceDistance ρ σ = (1 / 2) * ∑ i, |hA.eigenvalues i| := by
    unfold traceDistance
    simp only [hA, ↓reduceDIte]
  set A := ρ.mat - σ.mat with hAdef
  set U := eU hA
  set Y := Uᴴ * X * U
  have hY : Y.PosSemidef := hX.conjTranspose_mul_mul_same U
  have hIY : (1 - Y).PosSemidef := by
    have := hIX.conjTranspose_mul_mul_same U
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, eU_conj_mul hA] at this
  have htr : (X * A).trace = ∑ i, Y i i * ((hA.eigenvalues i : ℝ) : ℂ) := by
    conv_lhs => rw [spectral_eq hA]
    rw [show X * (U * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ) =
      (X * U * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))) * Uᴴ by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    rfl
  have hy0 : ∀ i, 0 ≤ (Y i i).re := fun i => diag_re_nonneg hY i
  have hy1 : ∀ i, (Y i i).re ≤ 1 := by
    intro i
    have := diag_re_nonneg hIY i
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at this
    linarith
  have hsum0 : ∑ i, hA.eigenvalues i = 0 := by
    rw [sum_eigenvalues_re, hAdef, Matrix.trace_sub, ρ.trace_one, σ.trace_one, sub_self,
      Complex.zero_re]
  have hre : (X * A).trace.re = ∑ i, (Y i i).re * hA.eigenvalues i := by
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_mul_ofReal]
  rw [hre, hTD]
  have hterm : ∀ i, (Y i i).re * hA.eigenvalues i ≤
      (|hA.eigenvalues i| + hA.eigenvalues i) / 2 := by
    intro i
    rcases le_or_gt 0 (hA.eigenvalues i) with h | h
    · rw [abs_of_nonneg h]; nlinarith [hy1 i]
    · rw [abs_of_neg h]; nlinarith [hy0 i]
  calc ∑ i, (Y i i).re * hA.eigenvalues i ≤ ∑ i, (|hA.eigenvalues i| + hA.eigenvalues i) / 2 :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (1 / 2) * ∑ i, |hA.eigenvalues i| := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsum0]; ring

end TestBound

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
