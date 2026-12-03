import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.QuantumPinsker

/-!
# Purification step of Lemma 1(2)

* **Powers–Størmer**: for `X, Y ⪰ 0` with `X² = ρ`, `Y² = σ`, `Re tr XY ≥ 1 - T(ρ, σ)`.
  (Replaces Fuchs–van de Graaf.)
* **Polar decomposition** of a square matrix, `Ψ = R U` with `R ⪰ 0` and `U` unitary, from the
  eigenbasis of `Ψ†Ψ` and an orthonormal-basis extension. (Replaces Uhlmann's theorem.)
* Reshaping a vector on `A ⊗ E ⊗ B̃` between the cuts `AE | B̃` and `AB̃ | E`.
* The embedding `|b⟩ ↦ |b⟩|0⟩` of `ℂ^{d_B}` into `ℂ^{d_B} ⊗ ℂ^{d²}`.
* The `ρ`-side of Lemma 1(2): if `I(A;B)_ρ ≥ 2 log₂ d - η`, there is `ρ̃` on `ℂ^d ⊗ ℂ^{d_B d²}`
  with `I(A;B̃)_ρ̃ = 2 log₂ d` and `T(ρ ⊗ |0⟩⟨0|, ρ̃) ≤ (2 ln 2 η)^{1/4}`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

/-- Density matrices with equal matrices are equal. -/
lemma densityMatrix_ext {n : ℕ} {ρ σ : DensityMatrix n} (h : ρ.mat = σ.mat) : ρ = σ := by
  cases ρ; cases σ; simp only at h; subst h; rfl

section ConjDiag

variable {n : ℕ}

lemma conj_diag_mul_conj_diag (W : Matrix (Fin n) (Fin n) ℂ) (hW : Wᴴ * W = 1)
    (f g : Fin n → ℂ) :
    W * Matrix.diagonal f * Wᴴ * (W * Matrix.diagonal g * Wᴴ) =
      W * Matrix.diagonal (fun i => f i * g i) * Wᴴ := by
  simp only [Matrix.mul_assoc]
  rw [mul_cancel_aux hW, ← Matrix.mul_assoc (Matrix.diagonal f), Matrix.diagonal_mul_diagonal]

lemma conj_diag_psd (W : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (W * Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) * Wᴴ).PosSemidef :=
  (Matrix.posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast hf i).mul_mul_conjTranspose_same W

lemma one_sub_conj_diag (W : Matrix (Fin n) (Fin n) ℂ) (hW' : W * Wᴴ = 1) (f : Fin n → ℝ) :
    1 - W * Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) * Wᴴ =
      W * Matrix.diagonal (fun i => ((1 - f i : ℝ) : ℂ)) * Wᴴ := by
  have e : Matrix.diagonal (fun i => ((1 - f i : ℝ) : ℂ)) =
      1 - Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Matrix.one_apply_ne hij]
  rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hW']

end ConjDiag

section PowersStormer

variable {m : ℕ}

/-- **Powers–Størmer inequality**: for `X, Y ⪰ 0` with `X² = ρ` and `Y² = σ`,
`Re tr(XY) ≥ 1 - T(ρ, σ)` (equivalently `‖X - Y‖₂² ≤ ‖ρ - σ‖₁`). -/
lemma trace_conj_mul (W D Z : Matrix (Fin m) (Fin m) ℂ) :
    (W * D * Wᴴ * Z).trace = (D * (Wᴴ * Z * W)).trace := by
  rw [show W * D * Wᴴ * Z = W * (D * Wᴴ * Z) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem powers_stormer (ρ σ : DensityMatrix m) {X Y : Matrix (Fin m) (Fin m) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hρ : ρ.mat = X * X) (hσ : σ.mat = Y * Y) :
    1 - traceDistance ρ σ ≤ (X * Y).trace.re := by
  have hC : (X - Y).IsHermitian := hX.isHermitian.sub hY.isHermitian
  have hW := eU_conj_mul hC
  have hW' := eU_mul_conj hC
  have hCs := spectral_eq hC
  have hdiag := eU_conj_spectral hC
  set W := eU hC
  set lam := hC.eigenvalues
  clear_value W lam
  set χ : Fin m → ℝ := fun i => if 0 ≤ lam i then 1 else 0 with hχ
  have hχ0 : ∀ i, 0 ≤ χ i := fun i => by simp only [hχ]; split_ifs <;> norm_num
  have hχ1 : ∀ i, 0 ≤ 1 - χ i := fun i => by simp only [hχ]; split_ifs <;> norm_num
  have hsl : ∀ i, (2 * χ i - 1) * lam i = |lam i| := by
    intro i; simp only [hχ]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  clear_value χ
  set P := W * Matrix.diagonal (fun i => ((χ i : ℝ) : ℂ)) * Wᴴ with hPdef
  set Q := W * Matrix.diagonal (fun i => ((2 * χ i - 1 : ℝ) : ℂ)) * Wᴴ with hQdef
  set Cabs := W * Matrix.diagonal (fun i => ((|lam i| : ℝ) : ℂ)) * Wᴴ with hCabs
  have hP : P.PosSemidef := conj_diag_psd W χ hχ0
  have hIP : (1 - P).PosSemidef := by
    rw [hPdef, one_sub_conj_diag W hW']; exact conj_diag_psd W _ hχ1
  have hQP : Q = (2 : ℂ) • P - 1 := by
    have hd : Matrix.diagonal (fun i => ((2 * χ i - 1 : ℝ) : ℂ)) =
        (2 : ℂ) • Matrix.diagonal (fun i => ((χ i : ℝ) : ℂ)) - 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Matrix.one_apply_ne hij]
    rw [hQdef, hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hW', Matrix.mul_smul,
      Matrix.smul_mul]
  have hfun1 : (fun i => ((2 * χ i - 1 : ℝ) : ℂ) * ((lam i : ℝ) : ℂ)) =
      fun i => ((|lam i| : ℝ) : ℂ) := funext fun i => by rw [← Complex.ofReal_mul, hsl]
  have hfun2 : (fun i => ((lam i : ℝ) : ℂ) * ((2 * χ i - 1 : ℝ) : ℂ)) =
      fun i => ((|lam i| : ℝ) : ℂ) := funext fun i => by rw [← Complex.ofReal_mul, mul_comm, hsl]
  have hQC : Q * (X - Y) = Cabs := by
    rw [hQdef, hCs, conj_diag_mul_conj_diag W hW, hfun1]
  have hCQ : (X - Y) * Q = Cabs := by
    rw [hQdef, hCs, conj_diag_mul_conj_diag W hW, hfun2]
  clear_value P Q Cabs
  -- `tr(Q(ρ - σ)) = tr(|X - Y|(X + Y))`
  have hstep : (Q * (ρ.mat - σ.mat)).trace = (Cabs * (X + Y)).trace := by
    have h2 : (2 : ℂ) • (X * X - Y * Y) = (X - Y) * (X + Y) + (X + Y) * (X - Y) := by
      simp only [sub_mul, mul_sub, add_mul, mul_add, two_smul]; abel
    have key : (Q * ((2 : ℂ) • (X * X - Y * Y))).trace = (2 : ℂ) * (Cabs * (X + Y)).trace := by
      rw [h2, Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, hQC, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (Q * (X + Y)), ← Matrix.mul_assoc, hCQ]
      ring
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at key
    rw [hρ, hσ]
    exact mul_left_cancel₀ two_ne_zero key
  -- `Re tr(Q(ρ - σ)) ≤ 2T`
  have hle2T : (Q * (ρ.mat - σ.mat)).trace.re ≤ 2 * traceDistance ρ σ := by
    have ht := trace_test_le_traceDistance ρ σ hP hIP
    rw [hQP, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.trace_sub ρ.mat, ρ.trace_one, σ.trace_one, sub_self, sub_zero, smul_eq_mul,
      Complex.mul_re]
    norm_num
    linarith
  -- `Re tr(|X - Y|(X + Y)) ≥ ∑ λᵢ²`
  have hge : ∑ i, lam i ^ 2 ≤ (Cabs * (X + Y)).trace.re := by
    have e : (Cabs * (X + Y)).trace =
        (Matrix.diagonal (fun i => ((|lam i| : ℝ) : ℂ)) * (Wᴴ * X * W + Wᴴ * Y * W)).trace := by
      rw [hCabs, trace_conj_mul, Matrix.mul_add, Matrix.add_mul]
    have hE := hX.conjTranspose_mul_mul_same W
    have hF := hY.conjTranspose_mul_mul_same W
    have hEF : ∀ i, (Wᴴ * X * W) i i - (Wᴴ * Y * W) i i = ((lam i : ℝ) : ℂ) := by
      intro i
      have := congrFun (congrFun hdiag i) i
      rw [Matrix.diagonal_apply_eq] at this
      rw [← this, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
    rw [e, Matrix.trace, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Matrix.diag, Matrix.diagonal_mul, Matrix.add_apply, Complex.re_ofReal_mul]
    have h1 := diag_re_nonneg hE i
    have h2 := diag_re_nonneg hF i
    have h3 := congrArg Complex.re (hEF i)
    rw [Complex.sub_re, Complex.ofReal_re] at h3
    rw [Complex.add_re]
    have : |lam i| ≤ ((Wᴴ * X * W) i i).re + ((Wᴴ * Y * W) i i).re := by
      rw [abs_le]; constructor <;> linarith
    calc lam i ^ 2 = |lam i| * |lam i| := by rw [← sq_abs, sq]
      _ ≤ _ := mul_le_mul_of_nonneg_left this (abs_nonneg _)
  -- `∑ λᵢ² = 2 - 2 Re tr(XY)`
  have hsq : ∑ i, lam i ^ 2 = 2 - 2 * (X * Y).trace.re := by
    have h1 : ((X - Y) * (X - Y)).trace = ∑ i, ((lam i : ℝ) : ℂ) * ((lam i : ℝ) : ℂ) := by
      rw [hCs]; exact trace_conj_diag_mul W hW _ _
    have h2 : ((X - Y) * (X - Y)).trace = 2 - 2 * (X * Y).trace := by
      rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        ← hρ, ← hσ, ρ.trace_one, σ.trace_one, Matrix.trace_mul_comm Y X]
      ring
    have := congrArg Complex.re (h1.symm.trans h2)
    rw [Complex.re_sum] at this
    simp only [← Complex.ofReal_mul, Complex.ofReal_re] at this
    simp only [sq]
    rw [this]
    simp [Complex.sub_re, Complex.mul_re]
  have := hstep ▸ hle2T
  linarith

end PowersStormer

section Polar

variable {m : ℕ}

/-- **Polar decomposition** of a square matrix: `Ψ = R U` with `R ⪰ 0` and `U U† = I`. -/
theorem exists_polar_sq (Ψ : Matrix (Fin m) (Fin m) ℂ) :
    ∃ R U : Matrix (Fin m) (Fin m) ℂ, R.PosSemidef ∧ U * Uᴴ = 1 ∧ Ψ = R * U := by
  classical
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self Ψ
  have hH : (Ψᴴ * Ψ).IsHermitian := hpsd.isHermitian
  have hev : ∀ j, 0 ≤ hH.eigenvalues j := hpsd.eigenvalues_nonneg
  have hW := eU_conj_mul hH
  have hW' := eU_mul_conj hH
  have hdiag := eU_conj_spectral hH
  set W := eU hH
  set ev := hH.eigenvalues
  set sv : Fin m → ℝ := fun j => Real.sqrt (ev j) with hsv
  set Z := Ψ * W with hZ
  have hZZ : Zᴴ * Z = Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ)) := by
    rw [hZ, Matrix.conjTranspose_mul, ← hdiag]; simp only [Matrix.mul_assoc]
  have hcol : ∀ j k, ∑ i, star (Z i j) * Z i k = if j = k then ((ev j : ℝ) : ℂ) else 0 := by
    intro j k
    have := congrFun (congrFun hZZ j) k
    rw [Matrix.mul_apply] at this
    simp only [Matrix.conjTranspose_apply] at this
    rw [this, Matrix.diagonal_apply]
  let v : Fin m → EuclideanSpace ℂ (Fin m) :=
    fun j => WithLp.toLp 2 (fun i => (((sv j)⁻¹ : ℝ) : ℂ) * Z i j)
  let S : Set (Fin m) := {j | 0 < ev j}
  have hv : Orthonormal ℂ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j, hj⟩ ⟨k, hk⟩
    simp only [Set.domRestrict, v, EuclideanSpace.inner_toLp_toLp, Subtype.mk.injEq]
    have e : (fun i => (((sv k)⁻¹ : ℝ) : ℂ) * Z i k) ⬝ᵥ star (fun i => (((sv j)⁻¹ : ℝ) : ℂ) * Z i j) =
        (((sv j)⁻¹ : ℝ) : ℂ) * (((sv k)⁻¹ : ℝ) : ℂ) * ∑ i, star (Z i j) * Z i k := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hst : star ((((sv j)⁻¹ : ℝ) : ℂ)) = (((sv j)⁻¹ : ℝ) : ℂ) := by simp
      rw [Pi.star_apply, star_mul', hst]
      ring
    rw [e, hcol]
    split_ifs with hjk
    · subst hjk
      have hs : sv j ^ 2 = ev j := Real.sq_sqrt (hev j)
      have hs0 : sv j ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← hs]
      norm_cast
      field_simp
    · simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  set Ut : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => (b j).ofLp i with hUt_def
  have hUt : Utᴴ * Ut = 1 := by
    ext j k
    have h := orthonormal_iff_ite.mp b.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, hUt_def, Matrix.of_apply]
    rw [← h, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.star_apply, mul_comm]
  have hUt' : Ut * Utᴴ = 1 := mul_eq_one_comm.mp hUt
  have hZU : Z = Ut * Matrix.diagonal (fun j => ((sv j : ℝ) : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [hUt_def, Matrix.of_apply]
    rcases (hev j).eq_or_lt with h0 | hpos
    · -- a zero column
      have hzz := hcol j j
      simp only [↓reduceIte] at hzz
      rw [← h0, Complex.ofReal_zero] at hzz
      have hz : ∑ i, ‖Z i j‖ ^ 2 = 0 := by
        have e : ((∑ i, ‖Z i j‖ ^ 2 : ℝ) : ℂ) = ∑ i, star (Z i j) * Z i j := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [normSq_eq_mul_star, mul_comm]
        exact_mod_cast e.trans hzz
      have hzi : Z i j = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hz i
          (Finset.mem_univ i)
        simpa using this
      have hs : sv j = 0 := by rw [hsv]; simp only [← h0, Real.sqrt_zero]
      rw [hzi, hs, Complex.ofReal_zero, mul_zero]
    · have hbj := hb j hpos
      rw [hbj]
      simp only [v, WithLp.ofLp_toLp]
      have hs0 : sv j ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [mul_comm, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0, Complex.ofReal_one,
        one_mul]
  refine ⟨Ut * Matrix.diagonal (fun j => ((sv j : ℝ) : ℂ)) * Utᴴ, Ut * Wᴴ,
    conj_diag_psd Ut sv (fun j => Real.sqrt_nonneg _), ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [mul_cancel_aux hW, hUt']
  · calc Ψ = Ψ * W * Wᴴ := by rw [Matrix.mul_assoc, hW', Matrix.mul_one]
      _ = Ut * Matrix.diagonal (fun j => ((sv j : ℝ) : ℂ)) * Wᴴ := by rw [← hZ, hZU]
      _ = _ := by simp only [Matrix.mul_assoc]; rw [mul_cancel_aux hUt]

/-- Polar decomposition for `Fin m × Fin m'` with `m' = m`. -/
theorem exists_polar {m' : ℕ} (h : m' = m) (Ψ : Matrix (Fin m) (Fin m') ℂ) :
    ∃ (R : Matrix (Fin m) (Fin m) ℂ) (U : Matrix (Fin m) (Fin m') ℂ),
      R.PosSemidef ∧ U * Uᴴ = 1 ∧ Ψ = R * U := by
  subst h; exact exists_polar_sq Ψ

end Polar

section Reshape

variable {d n p : ℕ}

/-- Reshape between the cuts `AE | B̃` and `AB̃ | E`: `(reshape X)_{(a,c),k} = X_{(a,k),c}`. -/
def reshape (X : Matrix (Fin (d * n)) (Fin p) ℂ) : Matrix (Fin (d * p)) (Fin n) ℂ :=
  Matrix.of fun i k => X (finProdFinEquiv ((finProdFinEquiv.symm i).1, k)) (finProdFinEquiv.symm i).2

/-- The inverse reshape: `(unreshape Y)_{(a,k),c} = Y_{(a,c),k}`. -/
def unreshape (Y : Matrix (Fin (d * p)) (Fin n) ℂ) : Matrix (Fin (d * n)) (Fin p) ℂ :=
  Matrix.of fun i c => Y (finProdFinEquiv ((finProdFinEquiv.symm i).1, c)) (finProdFinEquiv.symm i).2

lemma reshape_pair (X : Matrix (Fin (d * n)) (Fin p) ℂ) (a : Fin d) (c : Fin p) (k : Fin n) :
    reshape X (finProdFinEquiv (a, c)) k = X (finProdFinEquiv (a, k)) c := by
  simp only [reshape, Matrix.of_apply, Equiv.symm_apply_apply]

lemma unreshape_pair (Y : Matrix (Fin (d * p)) (Fin n) ℂ) (a : Fin d) (k : Fin n) (c : Fin p) :
    unreshape Y (finProdFinEquiv (a, k)) c = Y (finProdFinEquiv (a, c)) k := by
  simp only [unreshape, Matrix.of_apply, Equiv.symm_apply_apply]

lemma reshape_unreshape (Y : Matrix (Fin (d * p)) (Fin n) ℂ) : reshape (unreshape Y) = Y := by
  ext i k
  obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [reshape_pair, unreshape_pair]

lemma trace_reshape (X Y : Matrix (Fin (d * n)) (Fin p) ℂ) :
    ((reshape X)ᴴ * reshape Y).trace = (Xᴴ * Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm, sum_fin_mul_eq (fun i => ∑ k, star (reshape X i k) * reshape Y i k),
    Finset.sum_comm (f := fun c j => star (X j c) * Y j c),
    sum_fin_mul_eq (fun j => ∑ c, star (X j c) * Y j c)]
  simp only [reshape_pair]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma ptB_reshape (X : Matrix (Fin (d * n)) (Fin p) ℂ) :
    partialTraceB (dA := d) (dB := p) (reshape X * (reshape X)ᴴ) =
      partialTraceB (dA := d) (dB := n) (X * Xᴴ) := by
  ext a a'
  rw [ptB_pair, ptB_pair]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, reshape_pair]
  exact Finset.sum_comm

lemma ptA_reshape (X : Matrix (Fin (d * n)) (Fin p) ℂ) :
    partialTraceA (dA := d) (dB := p) (reshape X * (reshape X)ᴴ) = (Xᴴ * X).transpose := by
  ext c c'
  rw [ptA_pair, Matrix.transpose_apply, Matrix.mul_apply, sum_fin_mul_eq]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, reshape_pair]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma reshape_gram (X : Matrix (Fin (d * n)) (Fin p) ℂ) :
    (reshape X)ᴴ * reshape X = (partialTraceA (dA := d) (dB := n) (X * Xᴴ)).transpose := by
  ext k l
  rw [Matrix.transpose_apply, ptA_pair, Matrix.mul_apply, sum_fin_mul_eq]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, reshape_pair]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  ring

end Reshape

section Omega

variable {d k : ℕ}

lemma omega_ptB (μ : Fin k → ℝ) (hsum : ∑ l, μ l = 1) :
    partialTraceB (dA := d) (dB := k) (omegaMat d k μ) =
      (((1 : ℝ) / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext a a'
  rw [ptB_pair]
  simp only [omegaMat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : a = a'
  · subst h
    simp only [Matrix.diagonal_apply_eq, Equiv.symm_apply_apply, ↓reduceIte, mul_one]
    rw [← Complex.ofReal_sum, ← Finset.sum_div, hsum]
  · have : ∀ l : Fin k, finProdFinEquiv (a, l) ≠ finProdFinEquiv (a', l) := fun l e =>
      h (Prod.mk.inj (finProdFinEquiv.injective e)).1
    simp [Matrix.diagonal_apply_ne _ (this _), h]

lemma omega_ptA (hd : 0 < d) (μ : Fin k → ℝ) :
    partialTraceA (dA := d) (dB := k) (omegaMat d k μ) =
      Matrix.diagonal fun l => ((μ l : ℝ) : ℂ) := by
  ext l l'
  rw [ptA_pair]
  simp only [omegaMat]
  by_cases h : l = l'
  · subst h
    simp only [Matrix.diagonal_apply_eq, Equiv.symm_apply_apply]
    rw [← Complex.ofReal_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    congr 1; field_simp
  · have : ∀ a : Fin d, finProdFinEquiv (a, l) ≠ finProdFinEquiv (a, l') := fun a e =>
      h (Prod.mk.inj (finProdFinEquiv.injective e)).2
    simp [Matrix.diagonal_apply_ne _ (this _), Matrix.diagonal_apply_ne _ h]

lemma negPLogP_div {x D : ℝ} (hx : 0 ≤ x) (hD : 0 < D) :
    negPLogP (x / D) = negPLogP x / D + x * log2 D / D := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp [negPLogP]
  · have h1 : ¬ x / D ≤ 0 := not_le.mpr (div_pos hx' hD)
    have h2 : ¬ x ≤ 0 := not_le.mpr hx'
    simp only [negPLogP, h1, h2, ↓reduceIte, log2, Real.log_div hx'.ne' hD.ne']
    ring

lemma matEntropy_omega (hd : 0 < d) (μ : Fin k → ℝ) (hμ : ∀ l, 0 ≤ μ l) (hsum : ∑ l, μ l = 1) :
    matEntropy (omegaMat d k μ) = log2 d + ∑ l, negPLogP (μ l) := by
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  rw [omegaMat, matEntropy_diag_real, sum_fin_mul_eq]
  simp only [Equiv.symm_apply_apply, negPLogP_div (hμ _) hD]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul, hsum]
  field_simp
  ring

lemma matEntropy_maxMixed' (hd : 0 < d) :
    matEntropy ((((1 : ℝ) / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) = log2 d := by
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Matrix.smul_one_eq_diagonal, matEntropy_diag_real, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : ¬ (1 : ℝ) / d ≤ 0 := not_le.mpr (by positivity)
  have h1 : negPLogP (1 / (d : ℝ)) = (1 / d) * log2 d := by
    unfold negPLogP; rw [if_neg this]; unfold log2; rw [one_div, Real.log_inv]; ring
  rw [h1]
  field_simp

/-- `√ω = diag(√(μ_k / d))`. -/
noncomputable def omegaSqrt (d k : ℕ) (μ : Fin k → ℝ) : Matrix (Fin (d * k)) (Fin (d * k)) ℂ :=
  Matrix.diagonal fun i => ((Real.sqrt (μ (finProdFinEquiv.symm i).2 / d) : ℝ) : ℂ)

lemma omegaSqrt_psd (μ : Fin k → ℝ) : (omegaSqrt d k μ).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun i => by
    have := Real.sqrt_nonneg (μ (finProdFinEquiv.symm i).2 / d)
    exact_mod_cast this

lemma omegaSqrt_sq (μ : Fin k → ℝ) (hμ : ∀ l, 0 ≤ μ l) :
    omegaSqrt d k μ * omegaSqrt d k μ = omegaMat d k μ := by
  rw [omegaSqrt, omegaMat, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hμ _) (Nat.cast_nonneg _))]

end Omega

section Embed

/-- Isometries preserve the entropy of a positive semidefinite matrix. -/
lemma matEntropy_isometry_conj {m k : ℕ} (j : Matrix (Fin m) (Fin k) ℂ) (hj : jᴴ * j = 1)
    {X : Matrix (Fin k) (Fin k) ℂ} (hX : X.PosSemidef) : matEntropy (j * X * jᴴ) = matEntropy X := by
  have hH := hX.isHermitian
  set Y := eU hH * Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)) with hY
  have hYY : Y * Yᴴ = X := by
    rw [hY, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
    conv_rhs => rw [spectral_eq hH]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    congr 3; funext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]
  clear_value Y
  have e : j * X * jᴴ = (j * Y) * (j * Y)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    conv_lhs => rw [← hYY]
    simp only [Matrix.mul_assoc]
  rw [e, matEntropy_mul_conjTranspose_eq_conjTranspose_mul, Matrix.conjTranspose_mul]
  rw [show Yᴴ * jᴴ * (j * Y) = Yᴴ * (jᴴ * j) * Y by simp only [Matrix.mul_assoc], hj,
    Matrix.mul_one, ← matEntropy_mul_conjTranspose_eq_conjTranspose_mul, hYY]

variable {dB e : ℕ}

/-- `j : ℂ^{d_B} → ℂ^{d_B} ⊗ ℂ^e`, `|b⟩ ↦ |b⟩|0⟩`. -/
def embJ (dB e : ℕ) : Matrix (Fin (dB * e)) (Fin dB) ℂ :=
  Matrix.of fun i b => if (finProdFinEquiv.symm i).1 = b ∧ (finProdFinEquiv.symm i).2.val = 0
    then 1 else 0

lemma embJ_iso (he : 0 < e) : (embJ dB e)ᴴ * embJ dB e = 1 := by
  ext b b'
  rw [Matrix.mul_apply, sum_fin_mul_eq]
  simp only [Matrix.conjTranspose_apply, embJ, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single ⟨0, he⟩]
    · by_cases h : b = b'
      · subst h; simp
      · simp [h, Matrix.one_apply_ne h]
    · intro c _ hc
      have : c.val ≠ 0 := fun h => hc (Fin.ext h)
      simp [this]
    · simp
  · intro x _ hx; simp [hx]
  · simp

variable {d : ℕ}

/-- `J = I_A ⊗ j`. -/
def bigJ (d dB e : ℕ) : Matrix (Fin (d * (dB * e))) (Fin (d * dB)) ℂ :=
  kronMat (1 : Matrix (Fin d) (Fin d) ℂ) (embJ dB e)

lemma bigJ_iso (he : 0 < e) : (bigJ d dB e)ᴴ * bigJ d dB e = 1 := by
  rw [bigJ, kronMat_conjTranspose, kronMat_mul, Matrix.conjTranspose_one, Matrix.one_mul,
    embJ_iso he, kronMat_one]

lemma bigJ_kron (α : Matrix (Fin d) (Fin d) ℂ) (β : Matrix (Fin dB) (Fin dB) ℂ) :
    bigJ d dB e * kronMat α β * (bigJ d dB e)ᴴ = kronMat α (embJ dB e * β * (embJ dB e)ᴴ) := by
  rw [bigJ, kronMat_conjTranspose, kronMat_mul, kronMat_mul, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

lemma ptA_bigJ (he : 0 < e) (ρ : Matrix (Fin (d * dB)) (Fin (d * dB)) ℂ) :
    partialTraceA (dA := d) (dB := dB * e) (bigJ d dB e * ρ * (bigJ d dB e)ᴴ) =
      embJ dB e * partialTraceA (dA := d) (dB := dB) ρ * (embJ dB e)ᴴ := by
  apply eq_of_trace_mul
  intro Y
  calc (Y * partialTraceA (dA := d) (dB := dB * e) (bigJ d dB e * ρ * (bigJ d dB e)ᴴ)).trace
      = (kronMat (1 : Matrix (Fin d) (Fin d) ℂ) Y *
          (bigJ d dB e * ρ * (bigJ d dB e)ᴴ)).trace := (trace_one_kron_mul _ _).symm
    _ = ((bigJ d dB e)ᴴ * kronMat (1 : Matrix (Fin d) (Fin d) ℂ) Y * bigJ d dB e * ρ).trace := by
        rw [show kronMat (1 : Matrix (Fin d) (Fin d) ℂ) Y * (bigJ d dB e * ρ * (bigJ d dB e)ᴴ) =
          (kronMat (1 : Matrix (Fin d) (Fin d) ℂ) Y * bigJ d dB e * ρ) * (bigJ d dB e)ᴴ by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = (kronMat (1 : Matrix (Fin d) (Fin d) ℂ) ((embJ dB e)ᴴ * Y * embJ dB e) * ρ).trace := by
        rw [bigJ, kronMat_conjTranspose, kronMat_mul, kronMat_mul, Matrix.conjTranspose_one,
          Matrix.one_mul, Matrix.one_mul]
    _ = ((embJ dB e)ᴴ * Y * embJ dB e * partialTraceA (dA := d) (dB := dB) ρ).trace :=
        trace_one_kron_mul _ _
    _ = (Y * (embJ dB e * partialTraceA (dA := d) (dB := dB) ρ * (embJ dB e)ᴴ)).trace := by
        simp only [Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]

end Embed

section RhoSide

lemma rpow_quarter_bound {t L η : ℝ} (ht : 0 ≤ t) (h : 2 * t ^ 2 ≤ L * η) :
    Real.sqrt (2 * t) ≤ (2 * L * η) ^ (1 / 4 : ℝ) := by
  have h1 : (2 * t) ^ (2 : ℕ) ≤ 2 * L * η := by nlinarith
  have e : Real.sqrt (2 * t) = ((2 * t) ^ (2 : ℕ)) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [e]
  exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)

variable {d dB : ℕ}

/-- **The `ρ`-side of Lemma 1(2).** If `I(A;B)_ρ ≥ 2 log₂ d - η` on `ℂ^d ⊗ ℂ^{d_B}`, there is a
state `ρ̃` on `ℂ^d ⊗ (ℂ^{d_B} ⊗ ℂ^{d²})` with `I(A;B̃)_ρ̃ = 2 log₂ d` and
`T(ρ ⊗ |0⟩⟨0|, ρ̃) ≤ (2 ln 2 η)^{1/4}`. Route: the canonical purification of `ρ` gives an
`AE` state `G` with `D(G ‖ (I/d) ⊗ diag μ) = log₂ d + S(AB) - S(B) ≤ η`; Pinsker, the polar
decomposition `Ψ = √G U` of the purifying matrix, and Powers–Størmer give the purification
`√ω U` of `ω = (I/d) ⊗ diag μ`, whose `AB̃` marginal is `ρ̃`. -/
theorem rho_side (hd : 0 < d) (ρ : DensityMatrix (d * dB)) {η : ℝ}
    (hρ : 2 * log2 d - η ≤ qMutualInfo d dB ρ) :
    ∃ ρt : DensityMatrix (d * (dB * (d * d))),
      qMutualInfo d (dB * (d * d)) ρt = 2 * log2 d ∧
      traceDistance (conjState (bigJ d dB (d * d)) (bigJ_iso (Nat.mul_pos hd hd)) ρ) ρt ≤
        (2 * Real.log 2 * η) ^ (1 / 4 : ℝ) := by
  classical
  have he : 0 < d * d := Nat.mul_pos hd hd
  have hJ : (bigJ d dB (d * d))ᴴ * bigJ d dB (d * d) = 1 := bigJ_iso he
  have hρH := ρ.posSemidef.isHermitian
  have hμ0 : ∀ k, 0 ≤ muR ρ k := muR_nonneg ρ
  have hμsum : ∑ k, muR ρ k = 1 := by
    unfold muR; rw [sum_eigenvalues_re, ρ.trace_one, Complex.one_re]
  -- the canonical purification `Ψ₀ = U diag(√μ)` of `ρ`
  set Ψ0 : Matrix (Fin (d * dB)) (Fin (d * dB)) ℂ :=
    eU hρH * Matrix.diagonal (fun k => ((Real.sqrt (muR ρ k) : ℝ) : ℂ)) with hΨ0def
  have hsq : Matrix.diagonal (fun k => ((Real.sqrt (muR ρ k) : ℝ) : ℂ)) *
      Matrix.diagonal (fun k => ((Real.sqrt (muR ρ k) : ℝ) : ℂ)) =
      Matrix.diagonal (fun k => ((muR ρ k : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext k; exact sqrt_mul_sqrt_c _ (hμ0 k)
  have hDh : (Matrix.diagonal (fun k => ((Real.sqrt (muR ρ k) : ℝ) : ℂ)))ᴴ =
      Matrix.diagonal (fun k => ((Real.sqrt (muR ρ k) : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]; congr 1
  have hΨ0a : Ψ0 * Ψ0ᴴ = ρ.mat := by
    rw [hΨ0def, Matrix.conjTranspose_mul, hDh]
    conv_rhs => rw [spectral_eq hρH]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), hsq]
    rfl
  have hΨ0b : Ψ0ᴴ * Ψ0 = Matrix.diagonal (fun k => ((muR ρ k : ℝ) : ℂ)) := by
    rw [hΨ0def, Matrix.conjTranspose_mul, hDh]
    simp only [Matrix.mul_assoc]
    rw [mul_cancel_aux (eU_conj_mul hρH), hsq]
  clear_value Ψ0
  set ΨAB := bigJ d dB (d * d) * Ψ0 with hABdef
  have hABgram : ΨABᴴ * ΨAB = Matrix.diagonal (fun k => ((muR ρ k : ℝ) : ℂ)) := by
    rw [hABdef, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [mul_cancel_aux hJ, hΨ0b]
  have hABouter : ΨAB * ΨABᴴ = bigJ d dB (d * d) * ρ.mat * (bigJ d dB (d * d))ᴴ := by
    rw [hABdef, Matrix.conjTranspose_mul, ← hΨ0a]
    simp only [Matrix.mul_assoc]
  have htrAB : (ΨABᴴ * ΨAB).trace = 1 := by
    rw [hABgram, Matrix.trace_diagonal, ← Complex.ofReal_sum, hμsum, Complex.ofReal_one]
  clear_value ΨAB
  set Ψ' : Matrix (Fin (d * (d * dB))) (Fin (dB * (d * d))) ℂ := unreshape ΨAB with hΨ'def
  have hre : reshape Ψ' = ΨAB := reshape_unreshape _
  clear_value Ψ'
  have htrΨ' : (Ψ'ᴴ * Ψ').trace = 1 := by rw [← trace_reshape, hre, htrAB]
  -- the `AE` state `G`
  set G := rowState Ψ' htrΨ' with hGdef
  have hGA : partialTraceA (dA := d) (dB := d * dB) G.mat =
      Matrix.diagonal fun k => ((muR ρ k : ℝ) : ℂ) := by
    have h := reshape_gram Ψ'
    rw [hre, hABgram] at h
    change partialTraceA (dA := d) (dB := d * dB) (Ψ' * Ψ'ᴴ) = _
    rw [← Matrix.transpose_transpose (partialTraceA (dA := d) (dB := d * dB) (Ψ' * Ψ'ᴴ)), ← h,
      Matrix.diagonal_transpose]
  have hGS : vonNeumannEntropy G = matEntropy (partialTraceA (dA := d) (dB := dB) ρ.mat) := by
    rw [← matEntropy_eq_vonNeumannEntropy]
    change matEntropy (Ψ' * Ψ'ᴴ) = _
    rw [matEntropy_mul_conjTranspose_eq_conjTranspose_mul, ← matEntropy_transpose, ← ptA_reshape,
      hre, hABouter, ptA_bigJ he,
      matEntropy_isometry_conj _ (embJ_iso he) (partialTraceA_posSemidef ρ.posSemidef)]
  -- Pinsker: `2 T(G, ω)² ≤ (ln 2) η`
  set ω := omegaState hd (muR ρ) hμ0 hμsum with hωdef
  have hpin := pinsker_omega hd G (muR ρ) hμ0 hμsum hGA
  rw [hGS] at hpin
  have hSA : matEntropy (partialTraceB (dA := d) (dB := dB) ρ.mat) ≤ log2 d :=
    matEntropy_le_log2_of_posSemidef_trace_one (partialTraceB_posSemidef ρ.posSemidef)
      (by rw [partialTraceB_trace, ρ.trace_one]) hd
  have hHμ : ∑ l, negPLogP (muR ρ l) = vonNeumannEntropy ρ := rfl
  have hDη : log2 d + ∑ l, negPLogP (muR ρ l) -
      matEntropy (partialTraceA (dA := d) (dB := dB) ρ.mat) ≤ η := by
    unfold qMutualInfo at hρ; rw [hHμ]; linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTG : 2 * traceDistance G ω ^ 2 ≤ Real.log 2 * η :=
    hpin.trans (mul_le_mul_of_nonneg_left hDη hl.le)
  -- polar decomposition `Ψ' = R U`, `R = √G`
  obtain ⟨R, U, hR, hU, hΨRU⟩ := exists_polar (show dB * (d * d) = d * (d * dB) by ring) Ψ'
  have hRR : G.mat = R * R := by
    change Ψ' * Ψ'ᴴ = R * R
    rw [hΨRU, Matrix.conjTranspose_mul, hR.isHermitian.eq]
    simp only [Matrix.mul_assoc]
    rw [mul_cancel_aux hU]
  have hBpsd := omegaSqrt_psd (d := d) (muR ρ)
  have hBh : (omegaSqrt d (d * dB) (muR ρ))ᴴ = omegaSqrt d (d * dB) (muR ρ) := hBpsd.isHermitian.eq
  have hBB : ω.mat = omegaSqrt d (d * dB) (muR ρ) * omegaSqrt d (d * dB) (muR ρ) :=
    (omegaSqrt_sq (muR ρ) hμ0).symm
  have hPS := powers_stormer G ω hR hBpsd hRR hBB
  -- the purification `Φ' = √ω U` of `ω`
  set Φ' := omegaSqrt d (d * dB) (muR ρ) * U with hΦdef
  have hΦΦ : Φ' * Φ'ᴴ = omegaMat d (d * dB) (muR ρ) := by
    rw [hΦdef, Matrix.conjTranspose_mul, hBh]
    simp only [Matrix.mul_assoc]
    rw [mul_cancel_aux hU, omegaSqrt_sq (muR ρ) hμ0]
  have htrΦ : ((reshape Φ')ᴴ * reshape Φ').trace = 1 := by
    rw [trace_reshape, Matrix.trace_mul_comm, hΦΦ]; exact ω.trace_one
  clear_value Φ'
  refine ⟨rowState (reshape Φ') htrΦ, ?_, ?_⟩
  · -- `I(A;B̃)_ρ̃ = 2 log₂ d`
    unfold qMutualInfo
    have h1 : partialTraceB (dA := d) (dB := dB * (d * d)) (reshape Φ' * (reshape Φ')ᴴ) =
        (((1 : ℝ) / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [ptB_reshape, hΦΦ, omega_ptB (muR ρ) hμsum]
    have h2 : matEntropy (partialTraceA (dA := d) (dB := dB * (d * d))
        (reshape Φ' * (reshape Φ')ᴴ)) = log2 d + ∑ l, negPLogP (muR ρ l) := by
      rw [ptA_reshape, matEntropy_transpose, ← matEntropy_mul_conjTranspose_eq_conjTranspose_mul,
        hΦΦ, matEntropy_omega hd (muR ρ) hμ0 hμsum]
    have h3 : vonNeumannEntropy (rowState (reshape Φ') htrΦ) = ∑ l, negPLogP (muR ρ l) := by
      rw [← matEntropy_eq_vonNeumannEntropy]
      change matEntropy (reshape Φ' * (reshape Φ')ᴴ) = _
      rw [matEntropy_mul_conjTranspose_eq_conjTranspose_mul, reshape_gram, matEntropy_transpose,
        hΦΦ, omega_ptA hd, matEntropy_diag_real]
    change matEntropy (partialTraceB (dA := d) (dB := dB * (d * d))
        (reshape Φ' * (reshape Φ')ᴴ)) +
      matEntropy (partialTraceA (dA := d) (dB := dB * (d * d)) (reshape Φ' * (reshape Φ')ᴴ)) -
      vonNeumannEntropy (rowState (reshape Φ') htrΦ) = _
    rw [h1, matEntropy_maxMixed' hd, h2, h3]
    ring
  · -- `T(ρ ⊗ |0⟩⟨0|, ρ̃) ≤ (2 ln 2 η)^{1/4}`
    have htrAB' : (ΨABᴴ * ΨAB).trace = 1 := htrAB
    have hρe : conjState (bigJ d dB (d * d)) (bigJ_iso (Nat.mul_pos hd hd)) ρ =
        rowState ΨAB htrAB' := densityMatrix_ext (by
          change bigJ d dB (d * d) * ρ.mat * (bigJ d dB (d * d))ᴴ = ΨAB * ΨABᴴ
          rw [hABouter])
    rw [hρe]
    refine (traceDistance_rowState_le ΨAB (reshape Φ') htrAB' htrΦ).trans ?_
    refine (traceDistance_pure_le _ _ _ _).trans ?_
    have hip : ip (vecM (reshape Φ')) (vecM ΨAB) = (R * omegaSqrt d (d * dB) (muR ρ)).trace := by
      rw [ip_vecM, ← hre, trace_reshape, hΨRU, hΦdef, Matrix.conjTranspose_mul, hBh]
      rw [show Uᴴ * omegaSqrt d (d * dB) (muR ρ) * (R * U) =
        Uᴴ * (omegaSqrt d (d * dB) (muR ρ) * R * U) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
      rw [hU, Matrix.mul_one, Matrix.trace_mul_comm]
    rw [hip]
    calc Real.sqrt (2 * (1 - (R * omegaSqrt d (d * dB) (muR ρ)).trace.re))
        ≤ Real.sqrt (2 * traceDistance G ω) := Real.sqrt_le_sqrt (by linarith [hPS])
      _ ≤ _ := rpow_quarter_bound (traceDistance_nonneg _ _) hTG

end RhoSide

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
