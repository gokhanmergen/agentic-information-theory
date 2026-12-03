import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.QuantumPure
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Quantum part: the block-isotropic family (Theorem 5(2))

* Entropy of `a P + b Q` for orthogonal projections `P, Q` (`P Q = 0`): the spectrum lies in
  `{0, a, b}` (cubic annihilating polynomial), and interpolating `negPLogP` on `{0, a, b}` by
  `c₁ x + c₂ x²` gives `S = tr P · η(a) + tr Q · η(b)`.
* The block-isotropic states `ρ = (1-ε) Φ_k + ε Φ_{d-k}` and
  `σ = (1-ε) Φ_k + ε (Π_{k×k} - Φ_k)/(k² - 1)` on `ℂ^d ⊗ ℂ^d`, their partial traces,
  `T(ρ, σ) = ε`, and `I(A;B)_ρ - I(A;B)_σ = 2 h(ε) + ε log₂((k²-1)(d-k)²/k²)`.
* With `k = max(2, ⌊d^{1/3}⌋)` and `d ≥ 8`: an explicit form of the `d^{-2/3}` asymptotic.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

section TwoProj

variable {n : ℕ}

/-- An eigenvalue of a Hermitian `M` with `M³ - (a+b) M² + ab M = 0` lies in `{0, a, b}`. -/
lemma eigenvalue_cubic {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) {a b : ℝ}
    (h : M * M * M - ((a + b : ℝ) : ℂ) • (M * M) + ((a * b : ℝ) : ℂ) • M = 0) (i : Fin n) :
    hM.eigenvalues i * (hM.eigenvalues i - a) * (hM.eigenvalues i - b) = 0 := by
  set v : Fin n → ℂ := ⇑(hM.eigenvectorBasis i) with hv
  set l : ℝ := hM.eigenvalues i
  have hMv : M *ᵥ v = (l : ℂ) • v := by
    rw [hv, hM.mulVec_eigenvectorBasis i]
    rfl
  have hv0 : v ≠ 0 := by
    intro h0
    have hn := (hM.eigenvectorBasis).orthonormal.1 i
    have : hM.eigenvectorBasis i = 0 := by
      ext j
      exact congrFun h0 j
    rw [this, norm_zero] at hn
    exact zero_ne_one hn
  have key := congrArg (fun N => N *ᵥ v) h
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec,
    ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul, smul_smul] at key
  have hc : ((l * (l - a) * (l - b) : ℝ) : ℂ) • v = 0 := by
    rw [← key, ← sub_smul, ← add_smul]
    congr 1
    push_cast; ring
  rcases smul_eq_zero.mp hc with h1 | h1
  · exact_mod_cast h1
  · exact absurd h1 hv0

/-- `tr (M M) = ∑ λᵢ²` for Hermitian `M`. -/
lemma trace_mul_self_eq {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    (M * M).trace = ∑ i, ((hM.eigenvalues i ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_eq_sum_roots_charpoly, charpoly_sq_eq hM]
  have hne : ∏ i : Fin n, (Polynomial.X - Polynomial.C ((hM.eigenvalues i ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_prod _ _ hne]
  simp only [Polynomial.roots_X_sub_C]
  rw [Multiset.bind_singleton]
  rfl

/-- Interpolation through `0`: any `f` with `f 0 = 0` agrees on `{0, a, b}` with some
`c₁ x + c₂ x²`. -/
lemma interp_two (f : ℝ → ℝ) (hf0 : f 0 = 0) (a b : ℝ) :
    ∃ c₁ c₂ : ℝ, ∀ x : ℝ, x * (x - a) * (x - b) = 0 → f x = c₁ * x + c₂ * x ^ 2 := by
  have split : ∀ x : ℝ, x * (x - a) * (x - b) = 0 → x = 0 ∨ x = a ∨ x = b := by
    intro x hx
    rcases mul_eq_zero.mp hx with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h))
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · refine ⟨0, 0, fun x hx => ?_⟩
      rcases split x hx with h | h | h <;> subst_vars <;> simp [hf0]
    · refine ⟨f b / b, 0, fun x hx => ?_⟩
      rcases split x hx with h | h | h <;> subst_vars
      · simp [hf0]
      · simp [hf0]
      · field_simp; ring
  by_cases hb : b = 0
  · refine ⟨f a / a, 0, fun x hx => ?_⟩
    rcases split x hx with h | h | h <;> subst_vars
    · simp [hf0]
    · field_simp; ring
    · simp [hf0]
  by_cases hab : a = b
  · refine ⟨f a / a, 0, fun x hx => ?_⟩
    rcases split x hx with h | h | h <;> subst_vars
    · simp [hf0]
    · field_simp; ring
    · field_simp; ring
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  refine ⟨(f a * b ^ 2 - f b * a ^ 2) / (a * b * (b - a)),
    (f b * a - f a * b) / (a * b * (b - a)), fun x hx => ?_⟩
  rcases split x hx with h | h | h <;> subst_vars
  · simp [hf0]
  · field_simp; ring
  · field_simp; ring

section Proj

variable {P Q : Matrix (Fin n) (Fin n) ℂ}

lemma mul_eq_zero_symm (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hPQ : P * Q = 0) :
    Q * P = 0 := by
  have := congrArg Matrix.conjTranspose hPQ
  rwa [Matrix.conjTranspose_mul, hP.eq, hQ.eq, Matrix.conjTranspose_zero] at this

lemma isHermitian_real_smul {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (a : ℝ) :
    ((a : ℂ) • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

lemma twoProj_sq (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (a b : ℝ) :
    ((a : ℂ) • P + (b : ℂ) • Q) * ((a : ℂ) • P + (b : ℂ) • Q) =
      ((a ^ 2 : ℝ) : ℂ) • P + ((b ^ 2 : ℝ) : ℂ) • Q := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, hPP, hQQ, hPQ, hQP, smul_zero, add_zero,
    zero_add]
  push_cast; ring_nf

/-- **Entropy of `a P + b Q`** for Hermitian idempotents `P, Q` with `P Q = 0`:
`S(a P + b Q) = tr P · η(a) + tr Q · η(b)`. -/
lemma matEntropy_twoProj (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hPP : P * P = P)
    (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (a b : ℝ) :
    matEntropy ((a : ℂ) • P + (b : ℂ) • Q) =
      (P.trace).re * negPLogP a + (Q.trace).re * negPLogP b := by
  have hQP := mul_eq_zero_symm hP hQ hPQ
  set M := (a : ℂ) • P + (b : ℂ) • Q with hMdef
  have hM : M.IsHermitian := (isHermitian_real_smul hP a).add (isHermitian_real_smul hQ b)
  have hM2 : M * M = ((a ^ 2 : ℝ) : ℂ) • P + ((b ^ 2 : ℝ) : ℂ) • Q :=
    twoProj_sq hPP hQQ hPQ hQP a b
  have hM3 : M * M * M = ((a ^ 3 : ℝ) : ℂ) • P + ((b ^ 3 : ℝ) : ℂ) • Q := by
    rw [hM2, hMdef]
    simp only [add_mul, mul_add, smul_mul_smul_comm, hPP, hQQ, hPQ, hQP, smul_zero, add_zero,
      zero_add]
    push_cast; ring_nf
  have hcubic : M * M * M - ((a + b : ℝ) : ℂ) • (M * M) + ((a * b : ℝ) : ℂ) • M = 0 := by
    rw [hM3, hM2, hMdef]
    simp only [smul_add, smul_smul]
    rw [show (((a + b : ℝ) : ℂ) * ((a ^ 2 : ℝ) : ℂ)) = ((a ^ 3 : ℝ) : ℂ) + ((a * b : ℝ) : ℂ) * a by
        push_cast; ring,
      show (((a + b : ℝ) : ℂ) * ((b ^ 2 : ℝ) : ℂ)) = ((b ^ 3 : ℝ) : ℂ) + ((a * b : ℝ) : ℂ) * b by
        push_cast; ring, add_smul, add_smul]
    abel
  obtain ⟨c₁, c₂, hc⟩ := interp_two negPLogP nplp_zero a b
  have hlam := eigenvalue_cubic hM hcubic
  simp only [matEntropy, hM, ↓reduceDIte]
  have h1 : ∑ i, hM.eigenvalues i = a * (P.trace).re + b * (Q.trace).re := by
    have := hM.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re this
    rw [Complex.re_sum] at hre
    have hre' : M.trace.re = ∑ i, hM.eigenvalues i :=
      hre.trans (Finset.sum_congr rfl fun i _ => by simp)
    rw [← hre', hMdef, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re,
      smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have h2 : ∑ i, hM.eigenvalues i ^ 2 = a ^ 2 * (P.trace).re + b ^ 2 * (Q.trace).re := by
    have hre := congrArg Complex.re (trace_mul_self_eq hM)
    rw [Complex.re_sum] at hre
    simp only [Complex.ofReal_re] at hre
    rw [← hre, hM2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re,
      smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  calc ∑ i, negPLogP (hM.eigenvalues i)
      = ∑ i, (c₁ * hM.eigenvalues i + c₂ * hM.eigenvalues i ^ 2) :=
        Finset.sum_congr rfl fun i _ => hc _ (hlam i)
    _ = c₁ * ∑ i, hM.eigenvalues i + c₂ * ∑ i, hM.eigenvalues i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = (P.trace).re * (c₁ * a + c₂ * a ^ 2) + (Q.trace).re * (c₁ * b + c₂ * b ^ 2) := by
        rw [h1, h2]; ring
    _ = _ := by
        rw [← hc a (by ring), ← hc b (by ring)]

/-- `a P + b Q ⪰ 0` for `a, b ≥ 0`. -/
lemma posSemidef_twoProj (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hPP : P * P = P)
    (hQQ : Q * Q = Q) (hPQ : P * Q = 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a : ℂ) • P + (b : ℂ) • Q).PosSemidef := by
  have hQP := mul_eq_zero_symm hP hQ hPQ
  set X := ((Real.sqrt a : ℝ) : ℂ) • P + ((Real.sqrt b : ℝ) : ℂ) • Q
  have hX : X.IsHermitian :=
    (isHermitian_real_smul hP _).add (isHermitian_real_smul hQ _)
  have h := Matrix.posSemidef_conjTranspose_mul_self X
  rw [hX.eq, twoProj_sq hPP hQQ hPQ hQP, Real.sq_sqrt ha, Real.sq_sqrt hb] at h
  exact h

end Proj

end TwoProj

section BlockStates

variable {d : ℕ}

/-- `∑ₐ w(a) |a, a⟩` on `ℂ^d ⊗ ℂ^d` (index `a * d + b`). -/
noncomputable def diagVec (d : ℕ) (w : Fin d → ℝ) (i : Fin (d * d)) : ℂ :=
  if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2 then
    (w (finProdFinEquiv.symm i).1 : ℂ) else 0

/-- Weights of `|Φ_k⟩`: `1/√k` on the first `k` levels. -/
noncomputable def wLow (k : ℕ) (a : Fin d) : ℝ := if a.1 < k then (Real.sqrt k)⁻¹ else 0

/-- Weights of `|Φ_{d-k}⟩`: `1/√(d-k)` on the last `d - k` levels. -/
noncomputable def wHigh (d k : ℕ) (a : Fin d) : ℝ :=
  if k ≤ a.1 then (Real.sqrt ((d : ℝ) - k))⁻¹ else 0

/-- `|Φ_k⟩ = k^{-1/2} ∑_{i<k} |i, i⟩`. -/
noncomputable def phiLow (d k : ℕ) : Fin (d * d) → ℂ := diagVec d (wLow k)

/-- `|Φ_{d-k}⟩ = (d-k)^{-1/2} ∑_{i≥k} |i, i⟩`. -/
noncomputable def phiHigh (d k : ℕ) : Fin (d * d) → ℂ := diagVec d (wHigh d k)

/-- `Π_{k×k} = ∑_{i,j<k} |i, j⟩⟨i, j|`. -/
noncomputable def piLow (d k : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  Matrix.diagonal fun i =>
    if (finProdFinEquiv.symm i).1.1 < k ∧ (finProdFinEquiv.symm i).2.1 < k then 1 else 0

lemma diagVec_pair (w : Fin d → ℝ) (a b : Fin d) :
    diagVec d w (finProdFinEquiv (a, b)) = if a = b then (w a : ℂ) else 0 := by
  simp [diagVec]

lemma sum_fin_lt2 {R : Type*} [CommRing R] {k : ℕ} (hk : k ≤ d) (x y : R) :
    ∑ a : Fin d, (if a.1 < k then x else y) = k * x + (d - k : ℕ) * y := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then x else y) d]
  obtain ⟨m, rfl⟩ : ∃ m, d = k + m := ⟨d - k, by omega⟩
  rw [Finset.sum_range_add, Nat.add_sub_cancel_left]
  have h1 : ∑ i ∈ Finset.range k, (if i < k then x else y) = ∑ i ∈ Finset.range k, x :=
    Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
  have h2 : ∑ i ∈ Finset.range m, (if k + i < k then x else y) = ∑ i ∈ Finset.range m, y :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [h1, h2, Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
    nsmul_eq_mul, nsmul_eq_mul]

lemma ip_diagVec (w w' : Fin d → ℝ) :
    ip (diagVec d w) (diagVec d w') = ∑ a, ((w a * w' a : ℝ) : ℂ) := by
  unfold ip
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [diagVec_pair]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma wLow_sq (k : ℕ) (a : Fin d) : wLow k a * wLow k a = if a.1 < k then 1 / (k : ℝ) else 0 := by
  unfold wLow
  split_ifs
  · rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg k), one_div]
  · simp

lemma wHigh_sq {k : ℕ} (hkd : k ≤ d) (a : Fin d) :
    wHigh d k a * wHigh d k a = if a.1 < k then 0 else 1 / ((d : ℝ) - k) := by
  have : (0 : ℝ) ≤ (d : ℝ) - k := by
    have : (k : ℝ) ≤ d := by exact_mod_cast hkd
    linarith
  unfold wHigh
  split_ifs with h1 h2 h2
  · omega
  · rw [← mul_inv, Real.mul_self_sqrt this, one_div]
  · simp
  · omega

lemma wLow_wHigh (k : ℕ) (a : Fin d) : wLow k a * wHigh d k a = 0 := by
  unfold wLow wHigh
  split_ifs with h1 h2 <;> first | omega | simp

lemma ip_low_low {k : ℕ} (hk : 0 < k) (hkd : k ≤ d) : ip (phiLow d k) (phiLow d k) = 1 := by
  rw [phiLow, ip_diagVec]
  simp_rw [wLow_sq]
  rw [show (fun a : Fin d => (((if a.1 < k then 1 / (k : ℝ) else 0 : ℝ)) : ℂ)) =
      fun a : Fin d => if a.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 by
    funext a; split_ifs <;> simp, sum_fin_lt2 hkd]
  have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp
  ring

lemma ip_high_high {k : ℕ} (hkd : k < d) : ip (phiHigh d k) (phiHigh d k) = 1 := by
  rw [phiHigh, ip_diagVec]
  simp_rw [wHigh_sq hkd.le]
  rw [show (fun a : Fin d => (((if a.1 < k then 0 else 1 / ((d : ℝ) - k) : ℝ)) : ℂ)) =
      fun a : Fin d => if a.1 < k then 0 else ((1 / ((d : ℝ) - k) : ℝ) : ℂ) by
    funext a; split_ifs <;> simp, sum_fin_lt2 hkd.le]
  have hc : ((d - k : ℕ) : ℝ) = (d : ℝ) - k := by rw [Nat.cast_sub hkd.le]
  have hpos : (0 : ℝ) < (d : ℝ) - k := by
    have : (k : ℝ) < d := by exact_mod_cast hkd
    linarith
  rw [show ((d - k : ℕ) : ℂ) = (((d : ℝ) - k : ℝ) : ℂ) by rw [← hc]; push_cast; ring]
  rw [mul_zero, zero_add, ← Complex.ofReal_mul, mul_one_div_cancel hpos.ne', Complex.ofReal_one]

lemma ip_low_high (k : ℕ) : ip (phiLow d k) (phiHigh d k) = 0 := by
  rw [phiLow, phiHigh, ip_diagVec]
  simp [wLow_wHigh]

lemma ip_high_low (k : ℕ) : ip (phiHigh d k) (phiLow d k) = 0 := by
  rw [ip_swap, ip_low_high, star_zero]

end BlockStates

section BlockMatrices

variable {d k : ℕ}

/-- `|Φ_k⟩⟨Φ_k|`. -/
noncomputable def projLow (d k : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  outer (phiLow d k) (phiLow d k)

/-- `|Φ_{d-k}⟩⟨Φ_{d-k}|`. -/
noncomputable def projHigh (d k : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  outer (phiHigh d k) (phiHigh d k)

/-- `Π_{k×k} - |Φ_k⟩⟨Φ_k|`. -/
noncomputable def projRest (d k : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  piLow d k - projLow d k

lemma projLow_herm : (projLow d k).IsHermitian := outer_self_hermitian _
lemma projHigh_herm : (projHigh d k).IsHermitian := outer_self_hermitian _

lemma piLow_herm : (piLow d k).IsHermitian := by
  unfold piLow
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  ext i
  simp only [Pi.star_apply]
  split_ifs <;> simp

lemma projRest_herm : (projRest d k).IsHermitian := piLow_herm.sub projLow_herm

lemma projLow_idem (hk : 0 < k) (hkd : k ≤ d) : projLow d k * projLow d k = projLow d k := by
  rw [projLow, outer_mul_outer, ip_low_low hk hkd, one_smul]

lemma projHigh_idem (hkd : k < d) : projHigh d k * projHigh d k = projHigh d k := by
  rw [projHigh, outer_mul_outer, ip_high_high hkd, one_smul]

lemma projLow_projHigh : projLow d k * projHigh d k = 0 := by
  rw [projLow, projHigh, outer_mul_outer, ip_low_high, zero_smul]

lemma projHigh_projLow : projHigh d k * projLow d k = 0 := by
  rw [projLow, projHigh, outer_mul_outer, ip_high_low, zero_smul]

lemma piLow_idem : piLow d k * piLow d k = piLow d k := by
  unfold piLow
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

lemma diagonal_mul_outer (m u v : Fin (d * d) → ℂ) :
    Matrix.diagonal m * outer u v = outer (fun i => m i * u i) v := by
  ext i j
  simp only [Matrix.diagonal_mul, outer, Matrix.of_apply]
  ring

lemma mask_low (i : Fin (d * d)) :
    (if (finProdFinEquiv.symm i).1.1 < k ∧ (finProdFinEquiv.symm i).2.1 < k then (1 : ℂ) else 0) *
      phiLow d k i = phiLow d k i := by
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [Equiv.symm_apply_apply, phiLow, diagVec_pair, wLow]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a.1 < k <;> simp [ha]
  · simp [hab]

lemma mask_high (i : Fin (d * d)) :
    (if (finProdFinEquiv.symm i).1.1 < k ∧ (finProdFinEquiv.symm i).2.1 < k then (1 : ℂ) else 0) *
      phiHigh d k i = 0 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [Equiv.symm_apply_apply, phiHigh, diagVec_pair, wHigh]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a.1 < k
    · have : ¬ k ≤ a.1 := by omega
      simp [this]
    · simp [ha]
  · simp [hab]

lemma piLow_projLow : piLow d k * projLow d k = projLow d k := by
  rw [piLow, projLow, diagonal_mul_outer]
  congr 1
  funext i
  exact mask_low i

lemma piLow_projHigh : piLow d k * projHigh d k = 0 := by
  rw [piLow, projHigh, diagonal_mul_outer]
  have hm : (fun i => (if (finProdFinEquiv.symm i).1.1 < k ∧ (finProdFinEquiv.symm i).2.1 < k
      then (1 : ℂ) else 0) * phiHigh d k i) = 0 := funext mask_high
  rw [hm]
  ext i j
  simp [outer]

lemma projLow_piLow : projLow d k * piLow d k = projLow d k := by
  have h := congrArg Matrix.conjTranspose (piLow_projLow (d := d) (k := k))
  rwa [Matrix.conjTranspose_mul, projLow_herm.eq, piLow_herm.eq] at h

lemma projHigh_piLow : projHigh d k * piLow d k = 0 :=
  mul_eq_zero_symm piLow_herm projHigh_herm piLow_projHigh

lemma projRest_idem (hk : 0 < k) (hkd : k ≤ d) :
    projRest d k * projRest d k = projRest d k := by
  simp only [projRest, sub_mul, mul_sub, piLow_idem, piLow_projLow, projLow_piLow,
    projLow_idem hk hkd]
  abel

lemma projLow_projRest (hk : 0 < k) (hkd : k ≤ d) : projLow d k * projRest d k = 0 := by
  rw [projRest, mul_sub, projLow_piLow, projLow_idem hk hkd, sub_self]

lemma projHigh_projRest : projHigh d k * projRest d k = 0 := by
  rw [projRest, mul_sub, projHigh_piLow, projHigh_projLow, sub_self]

lemma projRest_projHigh : projRest d k * projHigh d k = 0 :=
  mul_eq_zero_symm projHigh_herm projRest_herm projHigh_projRest

lemma trace_projLow (hk : 0 < k) (hkd : k ≤ d) : (projLow d k).trace = 1 := by
  rw [projLow, trace_outer, ip_low_low hk hkd]

lemma trace_projHigh (hkd : k < d) : (projHigh d k).trace = 1 := by
  rw [projHigh, trace_outer, ip_high_high hkd]

lemma trace_piLow (hkd : k ≤ d) : (piLow d k).trace = ((k ^ 2 : ℕ) : ℂ) := by
  rw [piLow, Matrix.trace_diagonal, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  have : ∀ a b : Fin d, (if a.1 < k ∧ b.1 < k then (1 : ℂ) else 0) =
      (if a.1 < k then 1 else 0) * (if b.1 < k then 1 else 0) := by
    intro a b; split_ifs <;> simp_all
  simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, sum_fin_lt2 hkd]
  push_cast; ring

lemma trace_projRest (hk : 0 < k) (hkd : k ≤ d) :
    (projRest d k).trace = (((k : ℝ) ^ 2 - 1 : ℝ) : ℂ) := by
  rw [projRest, Matrix.trace_sub, trace_piLow hkd, trace_projLow hk hkd]
  push_cast; ring

end BlockMatrices

section PartialTraces

variable {d k : ℕ}

lemma ptB_eq (M : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) (a₁ a₂ : Fin d) :
    partialTraceB (dA := d) (dB := d) M a₁ a₂ =
      ∑ b, M (finProdFinEquiv (a₁, b)) (finProdFinEquiv (a₂, b)) := by
  simp only [partialTraceB, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [idx_eq, idx_eq]

lemma ptA_eq (M : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) (b₁ b₂ : Fin d) :
    partialTraceA (dA := d) (dB := d) M b₁ b₂ =
      ∑ a, M (finProdFinEquiv (a, b₁)) (finProdFinEquiv (a, b₂)) := by
  simp only [partialTraceA, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [idx_eq, idx_eq]

lemma ptB_add (M N : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) :
    partialTraceB (dA := d) (dB := d) (M + N) =
      partialTraceB (dA := d) (dB := d) M + partialTraceB (dA := d) (dB := d) N := by
  ext a₁ a₂
  simp [ptB_eq, Finset.sum_add_distrib]

lemma ptB_smul (c : ℂ) (M : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) :
    partialTraceB (dA := d) (dB := d) (c • M) = c • partialTraceB (dA := d) (dB := d) M := by
  ext a₁ a₂
  simp [ptB_eq, Finset.mul_sum]

lemma ptB_sub (M N : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) :
    partialTraceB (dA := d) (dB := d) (M - N) =
      partialTraceB (dA := d) (dB := d) M - partialTraceB (dA := d) (dB := d) N := by
  ext a₁ a₂
  simp [ptB_eq, Finset.sum_sub_distrib]

lemma ptA_add (M N : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) :
    partialTraceA (dA := d) (dB := d) (M + N) =
      partialTraceA (dA := d) (dB := d) M + partialTraceA (dA := d) (dB := d) N := by
  ext a₁ a₂
  simp [ptA_eq, Finset.sum_add_distrib]

lemma ptA_smul (c : ℂ) (M : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) :
    partialTraceA (dA := d) (dB := d) (c • M) = c • partialTraceA (dA := d) (dB := d) M := by
  ext a₁ a₂
  simp [ptA_eq, Finset.mul_sum]

lemma ptA_sub (M N : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) :
    partialTraceA (dA := d) (dB := d) (M - N) =
      partialTraceA (dA := d) (dB := d) M - partialTraceA (dA := d) (dB := d) N := by
  ext a₁ a₂
  simp [ptA_eq, Finset.sum_sub_distrib]

lemma ptB_outer_diagVec (w : Fin d → ℝ) :
    partialTraceB (dA := d) (dB := d) (outer (diagVec d w) (diagVec d w)) =
      Matrix.diagonal fun a => ((w a * w a : ℝ) : ℂ) := by
  ext a₁ a₂
  rw [ptB_eq]
  simp only [outer, Matrix.of_apply, diagVec_pair]
  rw [Finset.sum_eq_single a₁]
  · by_cases h : a₁ = a₂
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ptA_outer_diagVec (w : Fin d → ℝ) :
    partialTraceA (dA := d) (dB := d) (outer (diagVec d w) (diagVec d w)) =
      Matrix.diagonal fun a => ((w a * w a : ℝ) : ℂ) := by
  ext b₁ b₂
  rw [ptA_eq]
  simp only [outer, Matrix.of_apply, diagVec_pair]
  rw [Finset.sum_eq_single b₁]
  · by_cases h : b₁ = b₂
    · subst h; simp
    · simp [h]
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ptB_piLow (hkd : k ≤ d) :
    partialTraceB (dA := d) (dB := d) (piLow d k) =
      Matrix.diagonal fun a => if a.1 < k then (k : ℂ) else 0 := by
  ext a₁ a₂
  rw [ptB_eq]
  simp only [piLow, Matrix.diagonal_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
    and_true, Equiv.symm_apply_apply]
  by_cases h : a₁ = a₂
  · subst h
    simp only [↓reduceIte]
    by_cases ha : a₁.1 < k
    · simp only [ha, true_and, ↓reduceIte]
      rw [sum_fin_lt2 hkd]; simp
    · simp [ha]
  · simp [h]

lemma ptA_piLow (hkd : k ≤ d) :
    partialTraceA (dA := d) (dB := d) (piLow d k) =
      Matrix.diagonal fun a => if a.1 < k then (k : ℂ) else 0 := by
  ext b₁ b₂
  rw [ptA_eq]
  simp only [piLow, Matrix.diagonal_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
    true_and, Equiv.symm_apply_apply]
  by_cases h : b₁ = b₂
  · subst h
    simp only [↓reduceIte]
    by_cases hb : b₁.1 < k
    · simp only [hb, and_true, ↓reduceIte]
      rw [sum_fin_lt2 hkd]; simp
    · simp [hb]
  · simp [h]

end PartialTraces

section BlockFamily

variable {d k : ℕ}

/-- Trace distance from a positive square root of `(ρ - σ)²`. -/
lemma traceDistance_eq_of_sq {n : ℕ} {ρ σ : DensityMatrix n} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosSemidef) (hBA : B * B = (ρ.mat - σ.mat) * (ρ.mat - σ.mat)) :
    traceDistance ρ σ = (1 / 2) * (B.trace).re := by
  have hA : (ρ.mat - σ.mat).IsHermitian :=
    ρ.posSemidef.isHermitian.sub σ.posSemidef.isHermitian
  unfold traceDistance
  simp only [hA, ↓reduceDIte]
  rw [sum_abs_eigenvalues_eq hA hB hBA]

/-- `n · η(x/n) = η(x) + x log₂ n`. -/
lemma nplp_div_mul {x n : ℝ} (hx : 0 ≤ x) (hn : 0 < n) :
    n * negPLogP (x / n) = negPLogP x + x * log2 n := by
  have h1 : negPLogP (1 / n) = (1 / n) * log2 n := by
    have hn' : ¬ (1 / n ≤ 0) := by rw [not_le]; positivity
    unfold negPLogP
    simp only [hn', ↓reduceIte]
    unfold log2
    rw [one_div, Real.log_inv]
    ring
  rw [div_eq_mul_one_div, nplp_mul hx (by positivity), h1]
  field_simp
  ring

/-- The block-isotropic `ρ_AB = (1-ε)|Φ_k⟩⟨Φ_k| + ε|Φ_{d-k}⟩⟨Φ_{d-k}|`. -/
noncomputable def blockRho (d k : ℕ) (hk : 2 ≤ k) (hkd : k < d) (ε : ℝ) (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) : DensityMatrix (d * d) where
  mat := ((1 - ε : ℝ) : ℂ) • projLow d k + ((ε : ℝ) : ℂ) • projHigh d k
  posSemidef := posSemidef_twoProj projLow_herm projHigh_herm (projLow_idem (by omega) hkd.le)
    (projHigh_idem hkd) projLow_projHigh (by linarith) h0
  trace_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_projLow (by omega) hkd.le,
      trace_projHigh hkd]
    simp

/-- The block-isotropic `σ_AB = (1-ε)|Φ_k⟩⟨Φ_k| + ε (Π_{k×k} - |Φ_k⟩⟨Φ_k|)/(k² - 1)`. -/
noncomputable def blockSigma (d k : ℕ) (hk : 2 ≤ k) (hkd : k < d) (ε : ℝ) (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) : DensityMatrix (d * d) where
  mat := ((1 - ε : ℝ) : ℂ) • projLow d k + ((ε / ((k : ℝ) ^ 2 - 1) : ℝ) : ℂ) • projRest d k
  posSemidef := by
    have hK : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    exact posSemidef_twoProj projLow_herm projRest_herm (projLow_idem (by omega) hkd.le)
      (projRest_idem (by omega) hkd.le) (projLow_projRest (by omega) hkd.le) (by linarith)
      (div_nonneg h0 hK.le)
  trace_one := by
    have hK : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_projLow (by omega) hkd.le,
      trace_projRest (by omega) hkd.le, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hK.ne']
    push_cast; ring

lemma kSq_pos (hk : 2 ≤ k) : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

variable (hk : 2 ≤ k) (hkd : k < d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
include hk hkd h0 h1

lemma blockRho_entropy : vonNeumannEntropy (blockRho d k hk hkd ε h0 h1) = binaryEntropy ε := by
  rw [← matEntropy_eq_vonNeumannEntropy]
  change matEntropy (((1 - ε : ℝ) : ℂ) • projLow d k + ((ε : ℝ) : ℂ) • projHigh d k) = _
  rw [matEntropy_twoProj projLow_herm projHigh_herm (projLow_idem (by omega) hkd.le)
    (projHigh_idem hkd) projLow_projHigh, trace_projLow (by omega) hkd.le, trace_projHigh hkd]
  simp only [Complex.one_re, one_mul, binaryEntropy]
  ring

lemma blockSigma_entropy : vonNeumannEntropy (blockSigma d k hk hkd ε h0 h1) =
    binaryEntropy ε + ε * log2 ((k : ℝ) ^ 2 - 1) := by
  rw [← matEntropy_eq_vonNeumannEntropy]
  change matEntropy (((1 - ε : ℝ) : ℂ) • projLow d k +
    ((ε / ((k : ℝ) ^ 2 - 1) : ℝ) : ℂ) • projRest d k) = _
  rw [matEntropy_twoProj projLow_herm projRest_herm (projLow_idem (by omega) hkd.le)
    (projRest_idem (by omega) hkd.le) (projLow_projRest (by omega) hkd.le),
    trace_projLow (by omega) hkd.le, trace_projRest (by omega) hkd.le, Complex.ofReal_re,
    nplp_div_mul h0 (kSq_pos hk)]
  simp only [Complex.one_re, one_mul, binaryEntropy]
  ring

omit hk h0 h1 in
/-- Shared form of the reduced states: `diag(x on the first k levels, y on the rest)`. -/
lemma matEntropy_two_level (x y : ℝ) :
    matEntropy (Matrix.diagonal fun a : Fin d => (((if a.1 < k then x else y : ℝ)) : ℂ)) =
      k * negPLogP x + ((d : ℝ) - k) * negPLogP y := by
  rw [matEntropy_diag_real]
  simp_rw [apply_ite negPLogP]
  rw [sum_fin_lt2 hkd.le, Nat.cast_sub hkd.le]

lemma blockRho_ptB : partialTraceB (dA := d) (dB := d) (blockRho d k hk hkd ε h0 h1).mat =
    Matrix.diagonal fun a : Fin d =>
      (((if a.1 < k then (1 - ε) / k else ε / ((d : ℝ) - k) : ℝ)) : ℂ) := by
  change partialTraceB (dA := d) (dB := d)
    (((1 - ε : ℝ) : ℂ) • projLow d k + ((ε : ℝ) : ℂ) • projHigh d k) = _
  rw [ptB_add, ptB_smul, ptB_smul]
  simp only [projLow, projHigh, phiLow, phiHigh, ptB_outer_diagVec]
  ext a₁ a₂
  by_cases h : a₁ = a₂
  · subst h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    rw [wLow_sq, wHigh_sq hkd.le]
    split_ifs <;> push_cast <;> ring
  · simp [Matrix.diagonal_apply_ne _ h]

lemma blockRho_ptA : partialTraceA (dA := d) (dB := d) (blockRho d k hk hkd ε h0 h1).mat =
    Matrix.diagonal fun a : Fin d =>
      (((if a.1 < k then (1 - ε) / k else ε / ((d : ℝ) - k) : ℝ)) : ℂ) := by
  change partialTraceA (dA := d) (dB := d)
    (((1 - ε : ℝ) : ℂ) • projLow d k + ((ε : ℝ) : ℂ) • projHigh d k) = _
  rw [ptA_add, ptA_smul, ptA_smul]
  simp only [projLow, projHigh, phiLow, phiHigh, ptA_outer_diagVec]
  ext a₁ a₂
  by_cases h : a₁ = a₂
  · subst h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    rw [wLow_sq, wHigh_sq hkd.le]
    split_ifs <;> push_cast <;> ring
  · simp [Matrix.diagonal_apply_ne _ h]

lemma blockSigma_ptB : partialTraceB (dA := d) (dB := d) (blockSigma d k hk hkd ε h0 h1).mat =
    Matrix.diagonal fun a : Fin d => (((if a.1 < k then 1 / k else 0 : ℝ)) : ℂ) := by
  change partialTraceB (dA := d) (dB := d)
    (((1 - ε : ℝ) : ℂ) • projLow d k + ((ε / ((k : ℝ) ^ 2 - 1) : ℝ) : ℂ) • projRest d k) = _
  rw [ptB_add, ptB_smul, ptB_smul, projRest, ptB_sub, ptB_piLow hkd.le]
  simp only [projLow, phiLow, ptB_outer_diagVec]
  have hK := (kSq_pos hk).ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext a₁ a₂
  by_cases h : a₁ = a₂
  · subst h
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul]
    rw [wLow_sq]
    split_ifs
    · push_cast
      have hK' : ((k : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast hK
      have hk0' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
      field_simp
      ring
    · simp
  · simp [Matrix.diagonal_apply_ne _ h]

lemma blockSigma_ptA : partialTraceA (dA := d) (dB := d) (blockSigma d k hk hkd ε h0 h1).mat =
    Matrix.diagonal fun a : Fin d => (((if a.1 < k then 1 / k else 0 : ℝ)) : ℂ) := by
  change partialTraceA (dA := d) (dB := d)
    (((1 - ε : ℝ) : ℂ) • projLow d k + ((ε / ((k : ℝ) ^ 2 - 1) : ℝ) : ℂ) • projRest d k) = _
  rw [ptA_add, ptA_smul, ptA_smul, projRest, ptA_sub, ptA_piLow hkd.le]
  simp only [projLow, phiLow, ptA_outer_diagVec]
  have hK := (kSq_pos hk).ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext a₁ a₂
  by_cases h : a₁ = a₂
  · subst h
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul]
    rw [wLow_sq]
    split_ifs
    · push_cast
      have hK' : ((k : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast hK
      have hk0' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
      field_simp
      ring
    · simp
  · simp [Matrix.diagonal_apply_ne _ h]

lemma blockRho_marginal_entropy :
    matEntropy (Matrix.diagonal fun a : Fin d =>
      (((if a.1 < k then (1 - ε) / k else ε / ((d : ℝ) - k) : ℝ)) : ℂ)) =
      binaryEntropy ε + (1 - ε) * log2 k + ε * log2 ((d : ℝ) - k) := by
  rw [matEntropy_two_level hkd]
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hdk : (0 : ℝ) < (d : ℝ) - k := by
    have : (k : ℝ) < d := by exact_mod_cast hkd
    linarith
  rw [nplp_div_mul (by linarith) hk0, nplp_div_mul h0 hdk, binaryEntropy]
  ring

omit h0 h1 in
lemma blockSigma_marginal_entropy :
    matEntropy (Matrix.diagonal fun a : Fin d => (((if a.1 < k then 1 / k else 0 : ℝ)) : ℂ)) =
      log2 k := by
  rw [matEntropy_two_level hkd]
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [nplp_div_mul zero_le_one hk0, nplp_one, nplp_zero]
  ring

lemma qMI_blockRho : qMutualInfo d d (blockRho d k hk hkd ε h0 h1) =
    binaryEntropy ε + 2 * (1 - ε) * log2 k + 2 * ε * log2 ((d : ℝ) - k) := by
  unfold qMutualInfo
  rw [blockRho_ptB, blockRho_ptA, blockRho_marginal_entropy hk hkd h0 h1, blockRho_entropy]
  ring

lemma qMI_blockSigma : qMutualInfo d d (blockSigma d k hk hkd ε h0 h1) =
    2 * log2 k - binaryEntropy ε - ε * log2 ((k : ℝ) ^ 2 - 1) := by
  unfold qMutualInfo
  rw [blockSigma_ptB, blockSigma_ptA, blockSigma_marginal_entropy hk hkd,
    blockSigma_entropy]
  ring

/-- `T(ρ, σ) = ε` for the block-isotropic pair. -/
lemma traceDistance_block :
    traceDistance (blockRho d k hk hkd ε h0 h1) (blockSigma d k hk hkd ε h0 h1) = ε := by
  set c : ℝ := ε / ((k : ℝ) ^ 2 - 1) with hc
  have hK := kSq_pos hk
  have hc0 : 0 ≤ c := div_nonneg h0 hK.le
  have hA : (blockRho d k hk hkd ε h0 h1).mat - (blockSigma d k hk hkd ε h0 h1).mat =
      ((ε : ℝ) : ℂ) • projHigh d k + ((-c : ℝ) : ℂ) • projRest d k := by
    change (((1 - ε : ℝ) : ℂ) • projLow d k + ((ε : ℝ) : ℂ) • projHigh d k) -
      (((1 - ε : ℝ) : ℂ) • projLow d k + ((c : ℝ) : ℂ) • projRest d k) = _
    rw [Complex.ofReal_neg, neg_smul]
    abel
  have hPP := projHigh_idem (d := d) hkd
  have hRR := projRest_idem (d := d) (k := k) (by omega) hkd.le
  have hPR := projHigh_projRest (d := d) (k := k)
  have hRP := projRest_projHigh (d := d) (k := k)
  set B := ((ε : ℝ) : ℂ) • projHigh d k + ((c : ℝ) : ℂ) • projRest d k with hB
  have hBpsd : B.PosSemidef := posSemidef_twoProj projHigh_herm projRest_herm hPP hRR hPR h0 hc0
  have hBB : B * B = ((blockRho d k hk hkd ε h0 h1).mat - (blockSigma d k hk hkd ε h0 h1).mat) *
      ((blockRho d k hk hkd ε h0 h1).mat - (blockSigma d k hk hkd ε h0 h1).mat) := by
    rw [hA, hB, twoProj_sq hPP hRR hPR hRP, twoProj_sq hPP hRR hPR hRP, neg_sq]
  rw [traceDistance_eq_of_sq hBpsd hBB, hB, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, trace_projHigh hkd, trace_projRest (by omega) hkd.le, smul_eq_mul,
    smul_eq_mul, ← Complex.ofReal_mul, hc, div_mul_cancel₀ _ hK.ne']
  simp
  ring

/-- **Theorem 5(2), eq. (quantum-block-val).** -/
lemma block_val : qMutualInfo d d (blockRho d k hk hkd ε h0 h1) -
    qMutualInfo d d (blockSigma d k hk hkd ε h0 h1) =
      2 * binaryEntropy ε +
        ε * log2 (((k : ℝ) ^ 2 - 1) * ((d : ℝ) - k) ^ 2 / (k : ℝ) ^ 2) := by
  rw [qMI_blockRho, qMI_blockSigma]
  have hK := kSq_pos hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hdk : (0 : ℝ) < (d : ℝ) - k := by
    have : (k : ℝ) < d := by exact_mod_cast hkd
    linarith
  have hlog : log2 (((k : ℝ) ^ 2 - 1) * ((d : ℝ) - k) ^ 2 / (k : ℝ) ^ 2) =
      log2 ((k : ℝ) ^ 2 - 1) + 2 * log2 ((d : ℝ) - k) - 2 * log2 k := by
    unfold log2
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hK.ne' (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog]
  ring

end BlockFamily

section CubeRoot

/-- `k = max(2, ⌊d^{1/3}⌋)`, the block size of Theorem 5(2)'s asymptotic statement. -/
noncomputable def kCube (d : ℕ) : ℕ := max 2 ⌊(d : ℝ) ^ ((1 : ℝ) / 3)⌋₊

lemma log_one_sub_bounds {x : ℝ} (hx : x ≤ 1 / 4) :
    -x - 4 / 3 * x ^ 2 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x := by
  have hpos : 0 < 1 - x := by linarith
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    have : -x - 4 / 3 * x ^ 2 ≤ 1 - (1 - x)⁻¹ := by
      rw [show 1 - (1 - x)⁻¹ = -x / (1 - x) by field_simp; ring, le_div_iff₀ hpos]
      nlinarith [sq_nonneg x]
    linarith
  · have h := Real.log_le_sub_one_of_pos hpos
    linarith

/-- The cube-root estimate behind eq. (quantum-block-asymp): for `d ≥ 8` and `k = ⌊d^{1/3}⌋`,
`-27/d ≤ log₂((k²-1)(d-k)²/k²) - (2 log₂ d - (3/ln 2) d^{-2/3}) ≤ 0`. -/
lemma block_cube_gap {d : ℕ} (hd : 8 ≤ d) :
    2 ≤ kCube d ∧ kCube d < d ∧
      -(27 / (d : ℝ)) ≤ log2 (((kCube d : ℝ) ^ 2 - 1) * ((d : ℝ) - kCube d) ^ 2 /
          (kCube d : ℝ) ^ 2) - (2 * log2 d - 3 / Real.log 2 * (d : ℝ) ^ (-(2 : ℝ) / 3)) ∧
      log2 (((kCube d : ℝ) ^ 2 - 1) * ((d : ℝ) - kCube d) ^ 2 / (kCube d : ℝ) ^ 2) -
          (2 * log2 d - 3 / Real.log 2 * (d : ℝ) ^ (-(2 : ℝ) / 3)) ≤ 0 := by
  have hD : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) ≤ d := by linarith
  set t : ℝ := (d : ℝ) ^ ((1 : ℝ) / 3) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hD0 _
  have ht3 : t ^ 3 = d := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hD0]
    norm_num
  have ht2 : (2 : ℝ) ≤ t := by nlinarith [sq_nonneg t, sq_nonneg (t - 2)]
  have hu : (d : ℝ) ^ (-(2 : ℝ) / 3) = 1 / t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hD0, show -(2 : ℝ) / 3 = -((1 / 3) * (2 : ℕ)) by
      norm_num, Real.rpow_neg hD0]
    exact (one_div _).symm
  set m := ⌊t⌋₊ with hm
  have hm2 : 2 ≤ m := Nat.le_floor (by exact_mod_cast ht2)
  have hkm : kCube d = m := by
    unfold kCube; rw [← ht, ← hm]; exact max_eq_right hm2
  have hmt : (m : ℝ) ≤ t := Nat.floor_le ht0
  have htm : t < m + 1 := Nat.lt_floor_add_one t
  have hM2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmd : (m : ℝ) < d := by rw [← ht3]; nlinarith
  rw [hkm]
  refine ⟨hm2, by exact_mod_cast hmd, ?_⟩
  clear_value m t
  -- abbreviations
  set k : ℝ := (m : ℝ) with hk
  have hk0 : 0 < k := by linarith
  have hkt2 : t ≤ 2 * k := by linarith
  set x : ℝ := 1 / k ^ 2 with hx
  set y : ℝ := k / d with hy
  have hx0 : 0 ≤ x := by positivity
  have hx4 : x ≤ 1 / 4 := by
    rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hy0 : 0 ≤ y := by positivity
  have hy4 : y ≤ 1 / 4 := by
    rw [hy, ← ht3, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg t]
  obtain ⟨hxl, hxu⟩ := log_one_sub_bounds hx4
  obtain ⟨hyl, hyu⟩ := log_one_sub_bounds hy4
  have hd0 : (0 : ℝ) < d := by linarith
  have hk1 : 0 < k ^ 2 - 1 := by nlinarith
  have hdk : 0 < (d : ℝ) - k := by linarith
  -- the logarithm splits
  have hsplit : Real.log ((k ^ 2 - 1) * ((d : ℝ) - k) ^ 2 / k ^ 2) =
      2 * Real.log d + Real.log (1 - x) + 2 * Real.log (1 - y) := by
    have e : (k ^ 2 - 1) * ((d : ℝ) - k) ^ 2 / k ^ 2 = (d : ℝ) ^ 2 * ((1 - x) * (1 - y) ^ 2) := by
      rw [hx, hy]; field_simp
    have h1x : 0 < 1 - x := by linarith
    have h1y : 0 < 1 - y := by linarith
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul h1x.ne' (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  -- the cube identity
  have hcube : x + 2 * y - 3 / t ^ 2 = (t - k) ^ 2 * (t + 2 * k) / (k ^ 2 * t ^ 3) := by
    rw [hx, hy, ← ht3]; field_simp; ring
  have ht4 : 2 * (d : ℝ) ≤ t ^ 4 := by
    rw [← ht3]; nlinarith [pow_pos (by linarith : (0 : ℝ) < t) 3]
  have hc0 : 0 ≤ (t - k) ^ 2 * (t + 2 * k) / (k ^ 2 * t ^ 3) := by positivity
  have htpos : 0 < t := by linarith
  have hc1 : (t - k) ^ 2 * (t + 2 * k) / (k ^ 2 * t ^ 3) ≤ 12 / t ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (t - k) ^ 2 ≤ 1 := by nlinarith
    have h3 : t + 2 * k ≤ 3 * t := by linarith
    have hkk : t ^ 2 ≤ 4 * k ^ 2 := by nlinarith
    have hA : (t - k) ^ 2 * (t + 2 * k) ≤ 3 * t := by
      have := mul_le_mul hsq h3 (by positivity) (by norm_num)
      linarith
    have hB : 3 * t * t ^ 4 ≤ 12 * (k ^ 2 * t ^ 3) := by
      have : 3 * t * t ^ 4 = 3 * t ^ 3 * t ^ 2 := by ring
      rw [this]
      have : 12 * (k ^ 2 * t ^ 3) = 3 * t ^ 3 * (4 * k ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hkk (by positivity)
    calc (t - k) ^ 2 * (t + 2 * k) * t ^ 4 ≤ 3 * t * t ^ 4 :=
          mul_le_mul_of_nonneg_right hA (by positivity)
      _ ≤ _ := hB
  have hx2 : x ^ 2 ≤ 16 / t ^ 4 := by
    have h4 : t ^ 4 ≤ 16 * k ^ 4 :=
      calc t ^ 4 ≤ (2 * k) ^ 4 := pow_le_pow_left₀ (by linarith) hkt2 4
        _ = 16 * k ^ 4 := by ring
    rw [hx, div_pow, one_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact h4
  have hy2 : y ^ 2 ≤ 1 / t ^ 4 := by
    have hkk : k ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hk0.le hmt 2
    have h6 : k ^ 2 * t ^ 4 ≤ 1 * (t ^ 3) ^ 2 :=
      calc k ^ 2 * t ^ 4 ≤ t ^ 2 * t ^ 4 := mul_le_mul_of_nonneg_right hkk (by positivity)
        _ = 1 * (t ^ 3) ^ 2 := by ring
    rw [hy, ← ht3, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact h6
  have h36 : 36 / t ^ 4 ≤ 18 / (d : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hd0]; linarith
  have hexpr : log2 ((k ^ 2 - 1) * ((d : ℝ) - k) ^ 2 / k ^ 2) -
      (2 * log2 d - 3 / Real.log 2 * (d : ℝ) ^ (-(2 : ℝ) / 3)) =
      (Real.log (1 - x) + 2 * Real.log (1 - y) + 3 / t ^ 2) / Real.log 2 := by
    unfold log2
    rw [hsplit, hu]
    have hl0 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [div_sub' hl0, sub_div, mul_div_assoc]
    field_simp
    ring
  set w : ℝ := 1 / t ^ 4 with hw
  have e12 : 12 / t ^ 4 = 12 * w := by rw [hw]; ring
  have e16 : 16 / t ^ 4 = 16 * w := by rw [hw]; ring
  have e36 : 36 / t ^ 4 = 36 * w := by rw [hw]; ring
  rw [e12] at hc1
  rw [e16] at hx2
  rw [e36] at h36
  rw [← hcube] at hc1 hc0
  clear_value x y w k
  have hL : -(36 * w) ≤ Real.log (1 - x) + 2 * Real.log (1 - y) + 3 / t ^ 2 ∧
      Real.log (1 - x) + 2 * Real.log (1 - y) + 3 / t ^ 2 ≤ 0 := by
    constructor
    · linarith only [hxl, hyl, hx2, hy2, hc1]
    · linarith only [hxu, hyu, hc0]
  have hl2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this; linarith only [this]
  have hl0 : 0 < Real.log 2 := by linarith only [hl2]
  rw [hexpr]
  constructor
  · rw [le_div_iff₀ hl0]
    have : 27 / (d : ℝ) * Real.log 2 ≥ 18 / d := by
      rw [ge_iff_le, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd0]; linarith only [hl2]
    rw [neg_mul]
    exact le_trans (neg_le_neg this) (le_trans (neg_le_neg h36) hL.1)
  · exact div_nonpos_of_nonpos_of_nonneg hL.2 hl0.le

end CubeRoot

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
