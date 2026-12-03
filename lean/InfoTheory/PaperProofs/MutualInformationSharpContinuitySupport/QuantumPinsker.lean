import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.QuantumExtremizer

/-!
# Quantum Pinsker inequality (for Lemma 1(2))

* Trace-distance toolkit: the positive-part projection attains `T(ρ, σ)`, the triangle
  inequality, contraction under any map that pulls tests back to tests (isometric embeddings,
  partial traces).
* The scalar inequality `a ln(a/b) - a + b ≥ 3(a-b)²/(2(a+2b))`.
* **Quantum Pinsker** `2 T(ρ, τ)² ≤ D(ρ‖τ)` (natural logarithm), with
  `D(ρ‖τ) = ∑ᵢ aᵢ ln aᵢ - ∑ⱼ ⟨vⱼ|ρ|vⱼ⟩ ln bⱼ` for any orthonormal eigenbasis `(vⱼ, bⱼ)` of `τ`
  with `supp ρ ⊆ supp τ`. Route (no matrix logarithm, no operator convexity): in the two
  eigenbases, `D = ∑ᵢⱼ |⟨uᵢ|vⱼ⟩|² φ(aᵢ, bⱼ)` (Klein's decomposition) with
  `φ(a,b) ≥ 3(a-b)²/(2(a+2b))`, while `2T = tr((ρ - τ)U) = ∑ᵢⱼ (aᵢ - bⱼ)⟨uᵢ|vⱼ⟩⟨vⱼ|U|uᵢ⟩` for
  the sign unitary `U` of `ρ - τ`; Cauchy–Schwarz with weights `aᵢ + 2bⱼ` (total weight 3)
  gives `(2T)² ≤ 2D`.
* The two instances used in Lemma 1(2): `τ = ρ_A ⊗ ρ_B` (`D = (ln 2) I(A;B)`), and
  `τ = (I/d) ⊗ diag μ` for a state whose `A`-partial trace is `diag μ`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

section Scalar

/-- `k(x) = ln x - (x-1)(5x+1)/(2x(x+2))`. -/
noncomputable def pinskerAux (x : ℝ) : ℝ := Real.log x - (x - 1) * (5 * x + 1) / (2 * x * (x + 2))

lemma pinskerAux_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt pinskerAux ((x - 1) ^ 3 / (x ^ 2 * (x + 2) ^ 2)) x := by
  have h1 := Real.hasDerivAt_log hx.ne'
  have hnum : HasDerivAt (fun x : ℝ => (x - 1) * (5 * x + 1)) (1 * (5 * x + 1) + (x - 1) * 5) x :=
    ((hasDerivAt_id x).sub_const 1).mul (((hasDerivAt_id x).const_mul 5).add_const 1)
      |>.congr_deriv (by simp)
  have hden : HasDerivAt (fun x : ℝ => 2 * x * (x + 2)) (2 * (x + 2) + 2 * x * 1) x :=
    (((hasDerivAt_id x).const_mul 2).mul ((hasDerivAt_id x).add_const 2)).congr_deriv (by simp)
  have hne : 2 * x * (x + 2) ≠ 0 := by positivity
  have h2 := hnum.div hden hne
  have h3 := h1.sub h2
  have hfun : pinskerAux = (Real.log - (fun x : ℝ => (x - 1) * (5 * x + 1)) /
      fun x : ℝ => 2 * x * (x + 2)) := by
    funext y; simp [pinskerAux]
  rw [hfun]
  convert h3 using 1
  field_simp
  ring

lemma pinskerAux_cont : ContinuousOn pinskerAux (Set.Ioi 0) := by
  intro x hx
  exact (pinskerAux_hasDerivAt hx).continuousAt.continuousWithinAt

lemma pinskerAux_one : pinskerAux 1 = 0 := by simp [pinskerAux]

lemma pinskerAux_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ pinskerAux x := by
  rcases le_total 1 x with h | h
  · have hmono : MonotoneOn pinskerAux (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (pinskerAux_cont.mono fun y hy => lt_of_lt_of_le one_pos (Set.mem_Ici.mp hy)) ?_ ?_
      · intro y hy
        rw [interior_Ici] at hy
        exact (pinskerAux_hasDerivAt (lt_trans one_pos hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hy0 : 0 < y := lt_trans one_pos hy
        rw [(pinskerAux_hasDerivAt hy0).deriv]
        have : 0 ≤ (y - 1) ^ 3 := pow_nonneg (by linarith [Set.mem_Ioi.mp hy]) 3
        positivity
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
    rwa [pinskerAux_one] at this
  · have hanti : AntitoneOn pinskerAux (Set.Ioc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (pinskerAux_cont.mono fun y hy => hy.1) ?_ ?_
      · intro y hy
        rw [interior_Ioc] at hy
        exact (pinskerAux_hasDerivAt hy.1).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ioc] at hy
        rw [(pinskerAux_hasDerivAt hy.1).deriv]
        have h3 : (y - 1) ^ 3 ≤ 0 := by
          have : y - 1 ≤ 0 := by linarith [hy.2]
          have h' : 0 ≤ (1 - y) ^ 3 := pow_nonneg (by linarith) 3
          nlinarith [h']
        have hd : 0 < y ^ 2 * (y + 2) ^ 2 := by have := hy.1; positivity
        exact div_nonpos_of_nonpos_of_nonneg h3 hd.le
    have := hanti ⟨hx, h⟩ ⟨one_pos, le_rfl⟩ h
    rwa [pinskerAux_one] at this

/-- **Scalar Pinsker kernel**: `3(a-b)²/(2(a+2b)) ≤ a ln a - a ln b - a + b` for `a ≥ 0`, `b > 0`. -/
lemma scalar_pinsker {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    3 * (a - b) ^ 2 / (2 * (a + 2 * b)) ≤ a * Real.log a - a * Real.log b - a + b := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_mul, sub_zero, zero_sub, zero_add, neg_sq]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have hk := pinskerAux_nonneg (div_pos ha' hb)
    unfold pinskerAux at hk
    rw [Real.log_div ha'.ne' hb.ne'] at hk
    have e : (a / b - 1) * (5 * (a / b) + 1) / (2 * (a / b) * (a / b + 2)) =
        (a - b) * (5 * a + b) / (2 * a * (a + 2 * b)) := by
      field_simp
    rw [e, sub_nonneg] at hk
    have hk' := mul_le_mul_of_nonneg_left hk ha'.le
    have e2 : a * ((a - b) * (5 * a + b) / (2 * a * (a + 2 * b))) =
        (a - b) * (5 * a + b) / (2 * (a + 2 * b)) := by
      field_simp
    rw [e2] at hk'
    have e3 : a * Real.log a - a * Real.log b - a + b - 3 * (a - b) ^ 2 / (2 * (a + 2 * b)) =
        a * (Real.log a - Real.log b) - (a - b) * (5 * a + b) / (2 * (a + 2 * b)) := by
      field_simp
      ring
    linarith

end Scalar

section TraceTools

variable {n : ℕ}

lemma traceDistance_eq_half (ρ σ : DensityMatrix n) (hA : (ρ.mat - σ.mat).IsHermitian) :
    traceDistance ρ σ = (1 / 2) * ∑ i, |hA.eigenvalues i| := by
  unfold traceDistance
  simp only [hA, ↓reduceDIte]

lemma mul_cancel_aux {m k : ℕ} {X : Matrix (Fin m) (Fin k) ℂ} {Y : Matrix (Fin k) (Fin m) ℂ}
    (h : X * Y = 1) {p : ℕ} (Z : Matrix (Fin m) (Fin p) ℂ) : X * (Y * Z) = Z := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

/-- `tr(W D₁ W† · W D₂ W†) = ∑ d₁ d₂` for unitary `W`. -/
lemma trace_conj_diag_mul (W : Matrix (Fin n) (Fin n) ℂ) (hW : Wᴴ * W = 1) (f g : Fin n → ℂ) :
    (W * Matrix.diagonal f * Wᴴ * (W * Matrix.diagonal g * Wᴴ)).trace = ∑ i, f i * g i := by
  have : W * Matrix.diagonal f * Wᴴ * (W * Matrix.diagonal g * Wᴴ) =
      W * (Matrix.diagonal f * Matrix.diagonal g) * Wᴴ := by
    simp only [Matrix.mul_assoc]
    rw [mul_cancel_aux hW]
  rw [this, Matrix.trace_mul_cycle, hW, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]

lemma sum_eig_diff_zero (ρ σ : DensityMatrix n) (hA : (ρ.mat - σ.mat).IsHermitian) :
    ∑ i, hA.eigenvalues i = 0 := by
  rw [sum_eigenvalues_re, Matrix.trace_sub, ρ.trace_one, σ.trace_one, sub_self, Complex.zero_re]

/-- **The positive-part projection attains the trace distance**: there is a Hermitian
idempotent `0 ⪯ P ⪯ I` with `Re tr P(ρ - σ) = T(ρ, σ)`. -/
theorem exists_proj_traceDistance (ρ σ : DensityMatrix n) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧ P * P = P ∧
      (P * (ρ.mat - σ.mat)).trace.re = traceDistance ρ σ := by
  have hA : (ρ.mat - σ.mat).IsHermitian := ρ.posSemidef.isHermitian.sub σ.posSemidef.isHermitian
  have hW := eU_conj_mul hA
  have hW' := eU_mul_conj hA
  set W := eU hA
  set χ : Fin n → ℝ := fun i => if 0 ≤ hA.eigenvalues i then 1 else 0 with hχ
  have hχ0 : ∀ i, 0 ≤ χ i := fun i => by simp only [hχ]; split_ifs <;> norm_num
  have hχ1 : ∀ i, 0 ≤ 1 - χ i := fun i => by simp only [hχ]; split_ifs <;> norm_num
  have hχχ : ∀ i, χ i * χ i = χ i := fun i => by simp only [hχ]; split_ifs <;> norm_num
  set D := Matrix.diagonal (fun i => ((χ i : ℝ) : ℂ)) with hD
  refine ⟨W * D * Wᴴ, ?_, ?_, ?_, ?_⟩
  · exact (Matrix.posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast hχ0 i)
      |>.mul_mul_conjTranspose_same W
  · have : 1 - W * D * Wᴴ = W * Matrix.diagonal (fun i => (((1 - χ i : ℝ)) : ℂ)) * Wᴴ := by
      have e : Matrix.diagonal (fun i => (((1 - χ i : ℝ)) : ℂ)) = 1 - D := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [hD]
        · simp [hD, hij, Matrix.one_apply_ne hij]
      rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hW']
    rw [this]
    exact (Matrix.posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast hχ1 i)
      |>.mul_mul_conjTranspose_same W
  · have : D * D = D := by
      rw [hD, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; rw [← Complex.ofReal_mul, hχχ]
    simp only [Matrix.mul_assoc]
    rw [mul_cancel_aux hW, ← Matrix.mul_assoc D D, this]
  · rw [spectral_eq hA, trace_conj_diag_mul W hW, traceDistance_eq_half ρ σ hA, Complex.re_sum]
    have h0 := sum_eig_diff_zero ρ σ hA
    have hterm : ∀ i, (((χ i : ℝ) : ℂ) * ((hA.eigenvalues i : ℝ) : ℂ)).re =
        (|hA.eigenvalues i| + hA.eigenvalues i) / 2 := by
      intro i
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
      simp only [hχ]
      split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (not_le.mp h)]; ring
    simp_rw [hterm]
    rw [← Finset.sum_div, Finset.sum_add_distrib, h0]
    ring

/-- **Triangle inequality** for the trace distance. -/
theorem traceDistance_triangle (ρ ω σ : DensityMatrix n) :
    traceDistance ρ σ ≤ traceDistance ρ ω + traceDistance ω σ := by
  obtain ⟨P, hP, hIP, -, hT⟩ := exists_proj_traceDistance ρ σ
  have h1 := trace_test_le_traceDistance ρ ω hP hIP
  have h2 := trace_test_le_traceDistance ω σ hP hIP
  rw [← hT]
  have : P * (ρ.mat - σ.mat) = P * (ρ.mat - ω.mat) + P * (ω.mat - σ.mat) := by
    rw [← Matrix.mul_add]; congr 1; abel
  rw [this, Matrix.trace_add, Complex.add_re]
  linarith

/-- **Contraction under test pullback**: if every test on the new pair equals some test on the
old pair, the trace distance cannot increase. -/
theorem traceDistance_le_of_pullback {m : ℕ} (ρ' σ' : DensityMatrix m) (ρ σ : DensityMatrix n)
    (h : ∀ X : Matrix (Fin m) (Fin m) ℂ, X.PosSemidef → (1 - X).PosSemidef →
      ∃ Y : Matrix (Fin n) (Fin n) ℂ, Y.PosSemidef ∧ (1 - Y).PosSemidef ∧
        (X * (ρ'.mat - σ'.mat)).trace.re = (Y * (ρ.mat - σ.mat)).trace.re) :
    traceDistance ρ' σ' ≤ traceDistance ρ σ := by
  obtain ⟨P, hP, hIP, -, hT⟩ := exists_proj_traceDistance ρ' σ'
  obtain ⟨Y, hY, hIY, he⟩ := h P hP hIP
  rw [← hT, he]
  exact trace_test_le_traceDistance ρ σ hY hIY

/-- The state `J ρ J†` for an isometry `J` (`J† J = I`). -/
def conjState {m : ℕ} (J : Matrix (Fin m) (Fin n) ℂ) (hJ : Jᴴ * J = 1) (ρ : DensityMatrix n) :
    DensityMatrix m where
  mat := J * ρ.mat * Jᴴ
  posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same J
  trace_one := by rw [Matrix.trace_mul_cycle, hJ, Matrix.one_mul, ρ.trace_one]

/-- Isometric embeddings do not increase the trace distance. -/
theorem traceDistance_conjState_le {m : ℕ} (J : Matrix (Fin m) (Fin n) ℂ) (hJ : Jᴴ * J = 1)
    (ρ σ : DensityMatrix n) :
    traceDistance (conjState J hJ ρ) (conjState J hJ σ) ≤ traceDistance ρ σ := by
  refine traceDistance_le_of_pullback _ _ _ _ fun X hX hIX => ⟨Jᴴ * X * J,
    hX.conjTranspose_mul_mul_same J, ?_, ?_⟩
  · have : 1 - Jᴴ * X * J = Jᴴ * (1 - X) * J := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hJ]
    rw [this]; exact hIX.conjTranspose_mul_mul_same J
  · congr 1
    change (X * (J * ρ.mat * Jᴴ - J * σ.mat * Jᴴ)).trace = _
    rw [← Matrix.sub_mul, ← Matrix.mul_sub,
      show X * (J * (ρ.mat - σ.mat) * Jᴴ) = (X * J * (ρ.mat - σ.mat)) * Jᴴ by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]

/-- The state `Ψ Ψ†` for `tr Ψ†Ψ = 1` (the reduced state of the pure state `vec Ψ`). -/
def rowState {k : ℕ} (Ψ : Matrix (Fin n) (Fin k) ℂ) (h : (Ψᴴ * Ψ).trace = 1) :
    DensityMatrix n where
  mat := Ψ * Ψᴴ
  posSemidef := Matrix.posSemidef_self_mul_conjTranspose Ψ
  trace_one := by rw [Matrix.trace_mul_comm, h]

lemma vecM_norm {k : ℕ} (Ψ : Matrix (Fin n) (Fin k) ℂ) (h : (Ψᴴ * Ψ).trace = 1) :
    ∑ i, ‖vecM Ψ i‖ ^ 2 = 1 := by
  have h1 := ip_vecM Ψ Ψ
  rw [h] at h1
  have : ((∑ i, ‖vecM Ψ i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h1, ip, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [normSq_eq_mul_star, mul_comm]
  exact_mod_cast this

lemma kronMat_sub_left {m k : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (C : Matrix (Fin k) (Fin k) ℂ) :
    kronMat (A - B) C = kronMat A C - kronMat B C := by
  ext i j; simp [kronMat, sub_mul]

lemma trace_kron_one_outer {k : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (Ψ : Matrix (Fin n) (Fin k) ℂ) :
    (kronMat X (1 : Matrix (Fin k) (Fin k) ℂ) * outer (vecM Ψ) (vecM Ψ)).trace =
      (X * (Ψ * Ψᴴ)).trace := by
  rw [Matrix.trace_mul_comm, trace_outer_mul, kron_mulVec_vecM, ip_vecM, Matrix.transpose_one,
    Matrix.mul_one, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]

/-- **Partial trace contracts**: `T(Ψ Ψ†, Φ Φ†) ≤ T(|vec Ψ⟩⟨vec Ψ|, |vec Φ⟩⟨vec Φ|)`. -/
theorem traceDistance_rowState_le {k : ℕ} (Ψ Φ : Matrix (Fin n) (Fin k) ℂ)
    (hΨ : (Ψᴴ * Ψ).trace = 1) (hΦ : (Φᴴ * Φ).trace = 1) :
    traceDistance (rowState Ψ hΨ) (rowState Φ hΦ) ≤
      traceDistance (pureState (vecM Ψ) (vecM_norm Ψ hΨ)) (pureState (vecM Φ) (vecM_norm Φ hΦ)) := by
  refine traceDistance_le_of_pullback _ _ _ _ fun X hX hIX =>
    ⟨kronMat X (1 : Matrix (Fin k) (Fin k) ℂ), kronMat_posSemidef hX Matrix.PosSemidef.one, ?_, ?_⟩
  · have : (1 : Matrix (Fin (n * k)) (Fin (n * k)) ℂ) - kronMat X 1 = kronMat (1 - X) 1 := by
      rw [kronMat_sub_left, kronMat_one]
    rw [this]; exact kronMat_posSemidef hIX Matrix.PosSemidef.one
  · congr 1
    change (X * (Ψ * Ψᴴ - Φ * Φᴴ)).trace =
      (kronMat X 1 * (outer (vecM Ψ) (vecM Ψ) - outer (vecM Φ) (vecM Φ))).trace
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, trace_kron_one_outer,
      trace_kron_one_outer]

/-- `T(|ψ⟩⟨ψ|, |φ⟩⟨φ|) ≤ √(2(1 - Re⟨φ|ψ⟩))`. -/
theorem traceDistance_pure_le {N : ℕ} (ψ φ : Fin N → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1)
    (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) :
    traceDistance (pureState ψ hψ) (pureState φ hφ) ≤ Real.sqrt (2 * (1 - (ip φ ψ).re)) := by
  rcases lt_or_ge ‖ip φ ψ‖ 1 with hlt | hge
  · rw [traceDistance_pure ψ φ hψ hφ hlt]
    apply Real.sqrt_le_sqrt
    have h1 : (ip φ ψ).re ^ 2 ≤ ‖ip φ ψ‖ ^ 2 := by
      have := Complex.abs_re_le_norm (ip φ ψ)
      nlinarith [abs_nonneg (ip φ ψ).re, sq_abs (ip φ ψ).re]
    nlinarith [sq_nonneg (1 - (ip φ ψ).re)]
  · have hψ1 := ip_self_eq ψ hψ
    have hφ1 := ip_self_eq φ hφ
    set A := outer ψ ψ - outer φ φ with hAdef
    have hA : A.IsHermitian := (outer_self_hermitian ψ).sub (outer_self_hermitian φ)
    have htr := trace_pure_diff_sq ψ φ hψ1 hφ1
    rw [← hAdef] at htr
    have hcc : ip φ ψ * star (ip φ ψ) = ((‖ip φ ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hcc] at htr
    have hre : (Aᴴ * A).trace.re ≤ 0 := by
      rw [hA.eq, htr]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      norm_num
      nlinarith
    have hnn : 0 ≤ (Aᴴ * A).trace.re :=
      (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1
    have hz : (Aᴴ * A).trace = 0 := by
      have him : (Aᴴ * A).trace.im = 0 :=
        (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).2.symm
      apply Complex.ext
      · simp only [Complex.zero_re]; linarith
      · simpa using him
    have hA0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz
    have heq : pureState ψ hψ = pureState φ hφ := by
      have hm : (pureState ψ hψ).mat = (pureState φ hφ).mat := by
        rw [pureState_mat, pureState_mat]; exact sub_eq_zero.mp hA0
      cases h1 : pureState ψ hψ; cases h2 : pureState φ hφ
      rw [h1, h2] at hm
      simp only at hm
      subst hm; rfl
    rw [heq, traceDistance_self]
    exact Real.sqrt_nonneg _

end TraceTools

section Pinsker

variable {n : ℕ}

lemma normSq_row_sum {X : Matrix (Fin n) (Fin n) ℂ} (h : X * Xᴴ = 1) (i : Fin n) :
    ∑ j, ‖X i j‖ ^ 2 = 1 := by
  have h1 := congrFun (congrFun h i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have : ((∑ j, ‖X i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [normSq_eq_mul_star, Matrix.conjTranspose_apply]
  exact_mod_cast this

lemma normSq_col_sum {X : Matrix (Fin n) (Fin n) ℂ} (h : Xᴴ * X = 1) (j : Fin n) :
    ∑ i, ‖X i j‖ ^ 2 = 1 := by
  have h1 := congrFun (congrFun h j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have : ((∑ i, ‖X i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [normSq_eq_mul_star, Matrix.conjTranspose_apply, mul_comm]
  exact_mod_cast this

/-- **Quantum Pinsker inequality** (natural logarithm). Let `τ = V diag(b) V†` with `V` unitary,
`b ≥ 0`, and `supp ρ ⊆ supp τ` in the form `bⱼ = 0 ⇒ ⟨vⱼ|ρ|vⱼ⟩ = 0`. Then
`2 T(ρ, τ)² ≤ ∑ᵢ aᵢ ln aᵢ - ∑ⱼ ⟨vⱼ|ρ|vⱼ⟩ ln bⱼ = D(ρ‖τ)` (`aᵢ` the eigenvalues of `ρ`). -/
theorem pinsker_basis (ρ τ : DensityMatrix n) (V : Matrix (Fin n) (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hτ : τ.mat = V * Matrix.diagonal (fun j => ((b j : ℝ) : ℂ)) * Vᴴ)
    (hsupp : ∀ j, b j = 0 → ((Vᴴ * ρ.mat * V) j j).re = 0) :
    2 * traceDistance ρ τ ^ 2 ≤
      ∑ i, ρ.posSemidef.isHermitian.eigenvalues i *
          Real.log (ρ.posSemidef.isHermitian.eigenvalues i) -
        ∑ j, ((Vᴴ * ρ.mat * V) j j).re * Real.log (b j) := by
  classical
  have hρ := ρ.posSemidef.isHermitian
  set a := hρ.eigenvalues with ha_def
  have ha : ∀ i, 0 ≤ a i := ρ.posSemidef.eigenvalues_nonneg
  have hA : (eU hρ)ᴴ * eU hρ = 1 := eU_conj_mul hρ
  have hA' : eU hρ * (eU hρ)ᴴ = 1 := eU_mul_conj hρ
  have hρA : ρ.mat = eU hρ * Matrix.diagonal (fun i => ((a i : ℝ) : ℂ)) * (eU hρ)ᴴ :=
    spectral_eq hρ
  set A := eU hρ
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  -- the sign unitary `U = 2P - I`
  obtain ⟨P, hP, -, hPP, hPT⟩ := exists_proj_traceDistance ρ τ
  set U : Matrix (Fin n) (Fin n) ℂ := (2 : ℂ) • P - 1 with hUdef
  have hPh : Pᴴ = P := hP.isHermitian.eq
  have hUh : Uᴴ = U := by
    rw [hUdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hPh, Matrix.conjTranspose_one]
    congr 2
  have hUU : U * U = 1 := by
    rw [hUdef]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      hPP]
    module
  have hUT : (U * (ρ.mat - τ.mat)).trace.re = 2 * traceDistance ρ τ := by
    rw [hUdef, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, smul_mul_assoc,
      Matrix.trace_smul, Matrix.trace_sub ρ.mat, ρ.trace_one, τ.trace_one, sub_self, sub_zero,
      smul_eq_mul, ← hPT]
    simp
  -- the two unitaries `M = A†V`, `K = V†UA`
  set M := Aᴴ * V with hMdef
  set K := Vᴴ * U * A with hKdef
  have hM1 : M * Mᴴ = 1 := by
    rw [hMdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]; rw [mul_cancel_aux hV', hA]
  have hM2 : Mᴴ * M = 1 := by
    rw [hMdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]; rw [mul_cancel_aux hA', hV]
  have hK1 : K * Kᴴ = 1 := by
    rw [hKdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hUh]
    simp only [Matrix.mul_assoc]; rw [mul_cancel_aux hA', mul_cancel_aux hUU, hV]
  have hK2 : Kᴴ * K = 1 := by
    rw [hKdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hUh]
    simp only [Matrix.mul_assoc]; rw [mul_cancel_aux hV', mul_cancel_aux hUU, hA]
  -- `tr(U(ρ - τ)) = ∑ᵢⱼ (aᵢ - bⱼ) Mᵢⱼ Kⱼᵢ`
  have hclaim : (U * (ρ.mat - τ.mat)).trace =
      ∑ i, ∑ j, (((a i : ℝ) : ℂ) - ((b j : ℝ) : ℂ)) * M i j * K j i := by
    have e1 : (Matrix.diagonal (fun i => ((a i : ℝ) : ℂ)) * M * K).trace = (U * ρ.mat).trace := by
      have : Matrix.diagonal (fun i => ((a i : ℝ) : ℂ)) * M * K =
          (Matrix.diagonal (fun i => ((a i : ℝ) : ℂ)) * Aᴴ * U) * A := by
        rw [hMdef, hKdef]; simp only [Matrix.mul_assoc]; rw [mul_cancel_aux hV']
      rw [this, Matrix.trace_mul_comm, Matrix.trace_mul_comm U, hρA]
      simp only [Matrix.mul_assoc]
    have e2 : (M * Matrix.diagonal (fun j => ((b j : ℝ) : ℂ)) * K).trace = (U * τ.mat).trace := by
      have : M * Matrix.diagonal (fun j => ((b j : ℝ) : ℂ)) * K = Aᴴ * (τ.mat * U * A) := by
        rw [hMdef, hKdef, hτ]; simp only [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
      rw [hA', Matrix.mul_one, Matrix.trace_mul_comm]
    rw [Matrix.mul_sub, Matrix.trace_sub, ← e1, ← e2]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
      zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  -- weights and the measured distribution
  set w : Fin n → Fin n → ℝ := fun i j => ‖M i j‖ ^ 2 with hw
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => by positivity
  have hwrow : ∀ i, ∑ j, w i j = 1 := normSq_row_sum hM1
  have hwcol : ∀ j, ∑ i, w i j = 1 := normSq_col_sum hM2
  have hr : ∀ j, ((Vᴴ * ρ.mat * V) j j).re = ∑ i, w i j * a i := by
    intro j
    have : Vᴴ * ρ.mat * V = Mᴴ * Matrix.diagonal (fun i => ((a i : ℝ) : ℂ)) * M := by
      rw [hρA, hMdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [this]
    have : ((∑ i, w i j * a i : ℝ) : ℂ) =
        (Mᴴ * Matrix.diagonal (fun i => ((a i : ℝ) : ℂ)) * M) j j := by
      rw [Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.ofReal_mul, hw]
      simp only
      rw [normSq_eq_mul_star]; ring
    rw [← this, Complex.ofReal_re]
  have hsa : ∑ i, a i = 1 := by rw [ha_def, sum_eigenvalues_re, ρ.trace_one, Complex.one_re]
  have hsb : ∑ j, b j = 1 := by
    have h := τ.trace_one
    rw [hτ, Matrix.trace_mul_cycle, hV, Matrix.one_mul, Matrix.trace_diagonal] at h
    have := congrArg Complex.re h
    rw [Complex.re_sum] at this
    simpa using this
  -- support: `bⱼ = 0` and `wᵢⱼ > 0` force `aᵢ = 0`
  have hsupp' : ∀ i j, b j = 0 → w i j * a i = 0 := by
    intro i j hbj
    have h0 := hsupp j hbj
    rw [hr] at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw0 i j) (ha i)).mp h0 i
      (Finset.mem_univ i)
  -- the Klein decomposition of `D`
  set φ : ℝ → ℝ → ℝ := fun x y => x * Real.log x - x * Real.log y - x + y with hφ
  have hD : ∑ i, a i * Real.log (a i) - ∑ j, ((Vᴴ * ρ.mat * V) j j).re * Real.log (b j) =
      ∑ i, ∑ j, w i j * φ (a i) (b j) := by
    have expand : ∀ i j, w i j * φ (a i) (b j) = w i j * (a i * Real.log (a i)) -
        w i j * a i * Real.log (b j) - w i j * a i + w i j * b j := by
      intro i j; simp only [hφ]; ring
    have S1 : ∑ i, ∑ j, w i j * (a i * Real.log (a i)) = ∑ i, a i * Real.log (a i) := by
      simp_rw [← Finset.sum_mul, hwrow, one_mul]
    have S2 : ∑ i, ∑ j, w i j * a i * Real.log (b j) =
        ∑ j, ((Vᴴ * ρ.mat * V) j j).re * Real.log (b j) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hr]
    have S3 : ∑ i, ∑ j, w i j * a i = 1 := by
      simp_rw [← Finset.sum_mul, hwrow, one_mul, hsa]
    have S4 : ∑ i, ∑ j, w i j * b j = 1 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hwcol, one_mul, hsb]
    simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [S1, S2, S3, S4]
    ring
  -- Cauchy–Schwarz with weights `cᵢⱼ = aᵢ + 2bⱼ`
  set c : Fin n → Fin n → ℝ := fun i j => a i + 2 * b j with hc
  have hc0 : ∀ i j, 0 ≤ c i j := fun i j => by simp only [hc]; linarith [ha i, hb j]
  set f : Fin n × Fin n → ℝ := fun p => |a p.1 - b p.2| * ‖M p.1 p.2‖ / Real.sqrt (c p.1 p.2)
  set g : Fin n × Fin n → ℝ := fun p => Real.sqrt (c p.1 p.2) * ‖K p.2 p.1‖
  have hfg : ∀ i j, ‖(((a i : ℝ) : ℂ) - ((b j : ℝ) : ℂ)) * M i j * K j i‖ = f (i, j) * g (i, j) := by
    intro i j
    rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simp only [f, g]
    rcases (hc0 i j).eq_or_lt with h | h
    · have hai : a i = 0 := by simp only [hc] at h; linarith [ha i, hb j]
      have hbj : b j = 0 := by simp only [hc] at h; linarith [ha i, hb j]
      simp [hai, hbj]
    · have hs : Real.sqrt (c i j) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
      field_simp
  have hg2 : ∑ p, g p ^ 2 = 3 := by
    simp only [g, mul_pow, Real.sq_sqrt (hc0 _ _)]
    rw [Fintype.sum_prod_type]
    simp only [hc, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j => b j * ‖K j i‖ ^ 2)]
    simp only [← Finset.mul_sum, normSq_col_sum hK2, normSq_row_sum hK1, mul_one, hsa, hsb]
    norm_num
  have hf2 : ∑ p, f p ^ 2 ≤ (2 / 3) * ∑ i, ∑ j, w i j * φ (a i) (b j) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [f]
    rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (hc0 i j)]
    rcases (hb j).eq_or_lt with hbj | hbj
    · have h0 := hsupp' i j hbj.symm
      rcases mul_eq_zero.mp h0 with hw' | ha'
      · have hm : ‖M i j‖ ^ 2 = 0 := hw'
        rw [hm, hw']; simp
      · rw [ha', ← hbj]; simp [hφ]
    · have hs := scalar_pinsker (ha i) hbj
      have hwij := hw0 i j
      have e : (a i - b j) ^ 2 * ‖M i j‖ ^ 2 / c i j =
          w i j * (3 * (a i - b j) ^ 2 / (2 * (a i + 2 * b j))) * (2 / 3) := by
        simp only [hw, hc]; field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hs hwij
      simp only [hφ]
      nlinarith
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hT2 : 2 * traceDistance ρ τ ≤ ∑ p, f p * g p := by
    rw [← hUT, hclaim, Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← hfg]
    exact Complex.re_le_norm _
  have hT0 := traceDistance_nonneg ρ τ
  rw [ha_def] at hD
  rw [hD]
  have hsq : (2 * traceDistance ρ τ) ^ 2 ≤ (∑ p, f p * g p) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith) hT2
  rw [hg2] at hCS
  nlinarith

end Pinsker

section Instances

lemma sum_negPLogP_eq {k : ℕ} (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i, negPLogP (x i) = -(∑ i, x i * Real.log (x i)) / Real.log 2 := by
  have : ∀ i, negPLogP (x i) = -(x i * Real.log (x i)) / Real.log 2 := fun i => by
    rw [Known.negPLogP_eq_negMulLog (hx i), Real.negMulLog]; ring
  simp_rw [this]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

lemma vonNeumann_eq_log {k : ℕ} (ρ : DensityMatrix k) :
    vonNeumannEntropy ρ = -(∑ i, ρ.posSemidef.isHermitian.eigenvalues i *
      Real.log (ρ.posSemidef.isHermitian.eigenvalues i)) / Real.log 2 :=
  sum_negPLogP_eq _ ρ.posSemidef.eigenvalues_nonneg

variable {dA dB : ℕ}

/-- The marginal state `ρ_A`. -/
def margA (ρ : DensityMatrix (dA * dB)) : DensityMatrix dA where
  mat := partialTraceB (dA := dA) (dB := dB) ρ.mat
  posSemidef := partialTraceB_posSemidef ρ.posSemidef
  trace_one := by rw [partialTraceB_trace, ρ.trace_one]

/-- The marginal state `ρ_B`. -/
def margB (ρ : DensityMatrix (dA * dB)) : DensityMatrix dB where
  mat := partialTraceA (dA := dA) (dB := dB) ρ.mat
  posSemidef := partialTraceA_posSemidef ρ.posSemidef
  trace_one := by rw [partialTraceA_trace, ρ.trace_one]

lemma kron_diag_diag (α : Fin dA → ℝ) (β : Fin dB → ℝ) :
    kronMat (Matrix.diagonal fun i => ((α i : ℝ) : ℂ)) (Matrix.diagonal fun j => ((β j : ℝ) : ℂ)) =
      Matrix.diagonal fun i => ((α (finProdFinEquiv.symm i).1 * β (finProdFinEquiv.symm i).2 : ℝ) : ℂ) := by
  ext i j
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨a', b'⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [kron_pair]
  by_cases ha : a = a'
  · subst ha
    by_cases hb : b = b'
    · subst hb
      simp only [Matrix.diagonal_apply_eq, Equiv.symm_apply_apply, Complex.ofReal_mul]
    · have : finProdFinEquiv (a, b) ≠ finProdFinEquiv (a, b') := fun h =>
        hb (Prod.mk.inj (finProdFinEquiv.injective h)).2
      rw [Matrix.diagonal_apply_ne _ hb, Matrix.diagonal_apply_ne _ this, mul_zero]
  · have : finProdFinEquiv (a, b) ≠ finProdFinEquiv (a', b') := fun h =>
      ha (Prod.mk.inj (finProdFinEquiv.injective h)).1
    rw [Matrix.diagonal_apply_ne _ ha, Matrix.diagonal_apply_ne _ this, zero_mul]

/-- **Quantum Pinsker for the mutual information**:
`2 T(ρ_AB, ρ_A ⊗ ρ_B)² ≤ (ln 2) I(A;B)_ρ`. -/
theorem pinsker_qMI (σ : DensityMatrix (dA * dB)) :
    2 * traceDistance σ (kronDensity (margA σ) (margB σ)) ^ 2 ≤
      Real.log 2 * qMutualInfo dA dB σ := by
  classical
  have hA : (partialTraceB (dA := dA) (dB := dB) σ.mat).IsHermitian :=
    partialTraceB_isHermitian σ.posSemidef.isHermitian
  have hB : (partialTraceA (dA := dA) (dB := dB) σ.mat).IsHermitian :=
    partialTraceA_isHermitian σ.posSemidef.isHermitian
  set α := hA.eigenvalues with hαdef
  set β := hB.eigenvalues with hβdef
  have hα0 : ∀ k, 0 ≤ α k := (margA σ).posSemidef.eigenvalues_nonneg
  have hβ0 : ∀ l, 0 ≤ β l := (margB σ).posSemidef.eigenvalues_nonneg
  set V := kronMat (eU hA) (eU hB) with hVdef
  have hV : Vᴴ * V = 1 := kron_unitary (eU_conj_mul hA) (eU_conj_mul hB)
  set b : Fin (dA * dB) → ℝ := fun i => α (finProdFinEquiv.symm i).1 * β (finProdFinEquiv.symm i).2
    with hbdef
  have hb : ∀ j, 0 ≤ b j := fun j => mul_nonneg (hα0 _) (hβ0 _)
  have hτ : (kronDensity (margA σ) (margB σ)).mat =
      V * Matrix.diagonal (fun j => ((b j : ℝ) : ℂ)) * Vᴴ := by
    change kronMat (partialTraceB (dA := dA) (dB := dB) σ.mat)
      (partialTraceA (dA := dA) (dB := dB) σ.mat) = _
    rw [spectral_eq hA, spectral_eq hB, ← kronMat_mul, ← kronMat_mul, kron_diag_diag,
      hVdef, kronMat_conjTranspose]
  -- the measured distribution
  set N := Vᴴ * σ.mat * V with hNdef
  have hNpsd : N.PosSemidef := σ.posSemidef.conjTranspose_mul_mul_same V
  have hptB : partialTraceB (dA := dA) (dB := dB) N =
      Matrix.diagonal (fun a => ((α a : ℝ) : ℂ)) := by
    rw [hNdef, hVdef, ptB_kron_conj _ _ (eU_mul_conj hB), eU_conj_spectral hA]
  have hptA : partialTraceA (dA := dA) (dB := dB) N =
      Matrix.diagonal (fun b => ((β b : ℝ) : ℂ)) := by
    rw [hNdef, hVdef, ptA_kron_conj _ _ (eU_mul_conj hA), eU_conj_spectral hB]
  set r : Fin dA → Fin dB → ℝ := fun k l =>
    (N (finProdFinEquiv (k, l)) (finProdFinEquiv (k, l))).re with hrdef
  have hr0 : ∀ k l, 0 ≤ r k l := fun k l => diag_re_nonneg hNpsd _
  have hrA : ∀ k, ∑ l, r k l = α k := by
    intro k
    have h := congrFun (congrFun hptB k) k
    rw [ptB_pair, Matrix.diagonal_apply_eq] at h
    have := congrArg Complex.re h
    rw [Complex.re_sum, Complex.ofReal_re] at this
    exact this
  have hrB : ∀ l, ∑ k, r k l = β l := by
    intro l
    have h := congrFun (congrFun hptA l) l
    rw [ptA_pair, Matrix.diagonal_apply_eq] at h
    have := congrArg Complex.re h
    rw [Complex.re_sum, Complex.ofReal_re] at this
    exact this
  have hrleA : ∀ k l, r k l ≤ α k := fun k l => by
    rw [← hrA k]; exact Finset.single_le_sum (fun l _ => hr0 k l) (Finset.mem_univ l)
  have hrleB : ∀ k l, r k l ≤ β l := fun k l => by
    rw [← hrB l]; exact Finset.single_le_sum (fun k _ => hr0 k l) (Finset.mem_univ k)
  have hsupp : ∀ j, b j = 0 → ((Vᴴ * σ.mat * V) j j).re = 0 := by
    intro j hj
    obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [hbdef, Equiv.symm_apply_apply] at hj
    change r k l = 0
    rcases mul_eq_zero.mp hj with h | h
    · exact le_antisymm (h ▸ hrleA k l) (hr0 k l)
    · exact le_antisymm (h ▸ hrleB k l) (hr0 k l)
  have key := pinsker_basis σ (kronDensity (margA σ) (margB σ)) V hV b hb hτ hsupp
  have hlog : ∑ j, ((Vᴴ * σ.mat * V) j j).re * Real.log (b j) =
      ∑ k, α k * Real.log (α k) + ∑ l, β l * Real.log (β l) := by
    rw [sum_fin_mul_eq]
    have hterm : ∀ k l, r k l * Real.log (α k * β l) =
        r k l * Real.log (α k) + r k l * Real.log (β l) := by
      intro k l
      rcases (hr0 k l).eq_or_lt with h | h
      · rw [← h]; ring
      · rw [Real.log_mul (lt_of_lt_of_le h (hrleA k l)).ne' (lt_of_lt_of_le h (hrleB k l)).ne']
        ring
    have : ∀ k l, ((Vᴴ * σ.mat * V) (finProdFinEquiv (k, l)) (finProdFinEquiv (k, l))).re *
        Real.log (b (finProdFinEquiv (k, l))) = r k l * Real.log (α k * β l) := by
      intro k l; simp only [hbdef, Equiv.symm_apply_apply]; rfl
    simp_rw [this, hterm, Finset.sum_add_distrib]
    congr 1
    · simp_rw [← Finset.sum_mul, hrA]
    · rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hrB]
  rw [hlog] at key
  have hSA : matEntropy (partialTraceB (dA := dA) (dB := dB) σ.mat) =
      -(∑ k, α k * Real.log (α k)) / Real.log 2 := by
    rw [matEntropy_herm_eq hA]; exact sum_negPLogP_eq _ hα0
  have hSB : matEntropy (partialTraceA (dA := dA) (dB := dB) σ.mat) =
      -(∑ l, β l * Real.log (β l)) / Real.log 2 := by
    rw [matEntropy_herm_eq hB]; exact sum_negPLogP_eq _ hβ0
  unfold qMutualInfo
  rw [hSA, hSB, vonNeumann_eq_log]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  linarith

/-- `ω = (I/d) ⊗ diag μ` as a diagonal matrix on `Fin (d * k)`. -/
noncomputable def omegaMat (d k : ℕ) (μ : Fin k → ℝ) : Matrix (Fin (d * k)) (Fin (d * k)) ℂ :=
  Matrix.diagonal fun i => ((μ (finProdFinEquiv.symm i).2 / d : ℝ) : ℂ)

/-- The state `ω = (I/d) ⊗ diag μ`. -/
noncomputable def omegaState {d k : ℕ} (hd : 0 < d) (μ : Fin k → ℝ) (hμ : ∀ l, 0 ≤ μ l)
    (hsum : ∑ l, μ l = 1) : DensityMatrix (d * k) where
  mat := omegaMat d k μ
  posSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i => by
    have : (0 : ℝ) ≤ μ (finProdFinEquiv.symm i).2 / d := div_nonneg (hμ _) (Nat.cast_nonneg _)
    exact_mod_cast this
  trace_one := by
    rw [omegaMat, Matrix.trace_diagonal, sum_fin_mul_eq]
    simp only [Equiv.symm_apply_apply]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_one]
    simp_rw [← Complex.ofReal_sum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, hsum]
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp

/-- **Quantum Pinsker against `(I/d) ⊗ diag μ`**: if `tr_A X = diag μ` then
`2 T(X, (I/d) ⊗ diag μ)² ≤ (ln 2)(log₂ d + H(μ) - S(X))`. -/
theorem pinsker_omega {d k : ℕ} (hd : 0 < d) (X : DensityMatrix (d * k)) (μ : Fin k → ℝ)
    (hμ : ∀ l, 0 ≤ μ l) (hsum : ∑ l, μ l = 1)
    (hX : partialTraceA (dA := d) (dB := k) X.mat = Matrix.diagonal fun l => ((μ l : ℝ) : ℂ)) :
    2 * traceDistance X (omegaState hd μ hμ hsum) ^ 2 ≤
      Real.log 2 * (log2 d + ∑ l, negPLogP (μ l) - vonNeumannEntropy X) := by
  classical
  set b : Fin (d * k) → ℝ := fun i => μ (finProdFinEquiv.symm i).2 / d with hbdef
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hb : ∀ j, 0 ≤ b j := fun j => div_nonneg (hμ _) hD.le
  have hτ : (omegaState hd μ hμ hsum).mat =
      1 * Matrix.diagonal (fun j => ((b j : ℝ) : ℂ)) * (1 : Matrix (Fin (d * k)) (Fin (d * k)) ℂ)ᴴ := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]; rfl
  set r : Fin d → Fin k → ℝ := fun a l =>
    (X.mat (finProdFinEquiv (a, l)) (finProdFinEquiv (a, l))).re with hrdef
  have hr0 : ∀ a l, 0 ≤ r a l := fun a l => diag_re_nonneg X.posSemidef _
  have hrB : ∀ l, ∑ a, r a l = μ l := by
    intro l
    have h := congrFun (congrFun hX l) l
    rw [ptA_pair, Matrix.diagonal_apply_eq] at h
    have := congrArg Complex.re h
    rw [Complex.re_sum, Complex.ofReal_re] at this
    exact this
  have hrle : ∀ a l, r a l ≤ μ l := fun a l => by
    rw [← hrB l]; exact Finset.single_le_sum (fun a _ => hr0 a l) (Finset.mem_univ a)
  have hsupp : ∀ j, b j = 0 →
      (((1 : Matrix (Fin (d * k)) (Fin (d * k)) ℂ)ᴴ * X.mat *
        (1 : Matrix (Fin (d * k)) (Fin (d * k)) ℂ)) j j).re = 0 := by
    intro j hj
    obtain ⟨⟨a, l⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [hbdef, Equiv.symm_apply_apply] at hj
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    change r a l = 0
    have : μ l = 0 := by
      rcases div_eq_zero_iff.mp hj with h | h
      · exact h
      · exact absurd h hD.ne'
    exact le_antisymm (this ▸ hrle a l) (hr0 a l)
  have key := pinsker_basis X (omegaState hd μ hμ hsum) 1 (by simp) b hb hτ hsupp
  have hlog : ∑ j, (((1 : Matrix (Fin (d * k)) (Fin (d * k)) ℂ)ᴴ * X.mat *
      (1 : Matrix (Fin (d * k)) (Fin (d * k)) ℂ)) j j).re *
      Real.log (b j) = ∑ l, μ l * Real.log (μ l) - Real.log d := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, sum_fin_mul_eq]
    have hterm : ∀ a l, (X.mat (finProdFinEquiv (a, l)) (finProdFinEquiv (a, l))).re *
        Real.log (b (finProdFinEquiv (a, l))) = r a l * Real.log (μ l) - r a l * Real.log d := by
      intro a l
      simp only [hbdef, Equiv.symm_apply_apply]
      change r a l * _ = _
      rcases (hr0 a l).eq_or_lt with h | h
      · rw [← h]; ring
      · rw [Real.log_div (lt_of_lt_of_le h (hrle a l)).ne' hD.ne']; ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun a l => r a l * Real.log (μ l)),
      Finset.sum_comm (f := fun a l => r a l * Real.log d)]
    simp_rw [← Finset.sum_mul, hrB, hsum, one_mul]
  rw [hlog] at key
  rw [vonNeumann_eq_log, sum_negPLogP_eq _ hμ, log2]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  linarith

end Instances

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
