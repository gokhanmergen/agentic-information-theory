import CESC.Basic

/-!
# CESC.JointConvexity: joint convexity of the Umegaki relative entropy

For positive definite `X = V Λ V*`, `Y = U M U*` (spectral decompositions), put
`T = U* V`, `w_ij = |T_ij|²`. Then

* (Nussbaum–Szkoła) `D(X‖Y) = ∑_ij w_ij λ_j (log λ_j - log μ_i)`;
* for `s > 0` and every matrix `W`,
  `β_s(W; X, Y) := 2 Re Tr(W*X) - Re Tr(W*YW) - s Re Tr(W*WX) ≤ ψ_s(X,Y)
     := ∑_ij w_ij λ_j² / (μ_i + s λ_j)`, with equality for some `W`
  (coordinates `Z = U* W V`; termwise `2λ Re(z̄ t) - c|z|² ≤ λ²|t|²/c`);
* `D(X‖Y) = ∫_{s>0} (ψ_s(X,Y) - Tr X/(1+s)) ds`
  (`∫₀^∞ (λ/(μ+sλ) - 1/(1+s)) ds = log λ - log μ`).

Since `β_s(W; ·, ·)` is jointly linear, `ψ_s` is jointly convex, hence so is `D`
(`relEnt_jointly_convex`). Joint convexity is due to Lindblad (1974), building on Lieb's
concavity theorem (1973); the route used here (affine minorants plus an integral
representation) is a standard one, written without superoperators.
-/

open scoped Matrix ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CESC

open Matrix MeasureTheory Set Filter

/-! ### A scalar improper integral -/

lemma scalar_integral {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu) :
    IntegrableOn (fun s : ℝ => lam / (mu + s * lam) - 1 / (1 + s)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (lam / (mu + s * lam) - 1 / (1 + s)) = Real.log lam - Real.log mu := by
  set g : ℝ → ℝ := fun s => Real.log (mu + s * lam) - Real.log (1 + s) with hg
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (lam / (mu + x * lam) - 1 / (1 + x)) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have h1 : 0 < mu + x * lam := by positivity
    have h2 : 0 < 1 + x := by linarith
    have d1 : HasDerivAt (fun s : ℝ => mu + s * lam) lam x := by
      simpa using ((hasDerivAt_id x).mul_const lam).const_add mu
    have d2 : HasDerivAt (fun s : ℝ => 1 + s) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    have h := (d1.log h1.ne').sub (d2.log h2.ne')
    have hfun : g = (fun y : ℝ => Real.log (mu + y * lam)) - (fun y : ℝ => Real.log (1 + y)) := rfl
    rw [hfun]
    exact h
  have hlim : Tendsto g atTop (nhds (Real.log lam)) := by
    have hratio : Tendsto (fun s : ℝ => (mu + s * lam) / (1 + s)) atTop (nhds lam) := by
      have hinv : Tendsto (fun s : ℝ => (1 + s)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
      have : Tendsto (fun s : ℝ => lam + (mu - lam) * (1 + s)⁻¹) atTop (nhds (lam + (mu - lam) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
      rw [mul_zero, add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      field_simp
      ring
    have hlog := (Real.continuousAt_log hl.ne').tendsto.comp hratio
    refine hlog.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp only [Function.comp, hg]
    rw [Real.log_div (by positivity) (by positivity)]
  have hg0 : g 0 = Real.log mu := by simp [hg]
  have hsign : ∀ x ∈ Ioi (0 : ℝ),
      lam / (mu + x * lam) - 1 / (1 + x) = (lam - mu) / ((mu + x * lam) * (1 + x)) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have h1 : 0 < mu + x * lam := by positivity
    field_simp
    ring
  rcases le_total mu lam with hle | hle
  · have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ lam / (mu + x * lam) - 1 / (1 + x) := by
      intro x hx
      have hx0 : (0 : ℝ) < x := hx
      rw [hsign x hx]
      exact div_nonneg (by linarith) (by positivity)
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim, hg0]
  · have hneg : ∀ x ∈ Ioi (0 : ℝ), lam / (mu + x * lam) - 1 / (1 + x) ≤ 0 := by
      intro x hx
      have hx0 : (0 : ℝ) < x := hx
      rw [hsign x hx]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    refine ⟨integrableOn_Ioi_deriv_of_nonpos' hderiv hneg hlim, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonpos' hderiv hneg hlim, hg0]

/-! ### Termwise maximisation -/

lemma re_star_mul (z t : ℂ) : (star z * t).re = z.re * t.re + z.im * t.im := by
  simp [Complex.mul_re]

lemma term_le {lam c : ℝ} (hc : 0 < c) (z t : ℂ) :
    2 * lam * (star z * t).re - c * Complex.normSq z ≤ lam ^ 2 * Complex.normSq t / c := by
  rw [le_div_iff₀ hc, re_star_mul, Complex.normSq_apply, Complex.normSq_apply]
  have key : lam ^ 2 * (t.re * t.re + t.im * t.im) -
      (2 * lam * (z.re * t.re + z.im * t.im) - c * (z.re * z.re + z.im * z.im)) * c =
      (c * z.re - lam * t.re) ^ 2 + (c * z.im - lam * t.im) ^ 2 := by ring
  nlinarith [sq_nonneg (c * z.re - lam * t.re), sq_nonneg (c * z.im - lam * t.im)]

lemma term_eq {lam c : ℝ} (hc : 0 < c) (t : ℂ) :
    2 * lam * (star (((lam / c : ℝ) : ℂ) * t) * t).re -
      c * Complex.normSq (((lam / c : ℝ) : ℂ) * t) = lam ^ 2 * Complex.normSq t / c := by
  rw [re_star_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_apply]
  have h1 : (((lam / c : ℝ) : ℂ) * t).re = lam / c * t.re := by simp
  have h2 : (((lam / c : ℝ) : ℂ) * t).im = lam / c * t.im := by simp
  rw [h1, h2]
  field_simp
  ring

/-! ### Coordinates -/

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma trace_conj_unitary {V : Matrix n n ℂ} (hV : star V * V = 1) (A : Matrix n n ℂ) :
    (V * A * star V).trace = A.trace := by
  rw [trace_mul_cycle, hV, Matrix.one_mul]

/-- Trace identities in the coordinates `Z` (with `W = U Z V*`). -/
lemma traces_coord {U V : Matrix n n ℂ} (hU : star U * U = 1) (hV : star V * V = 1)
    (Λ M Z : Matrix n n ℂ) :
    (star (U * Z * star V) * (V * Λ * star V)).trace = (star Z * (star U * V) * Λ).trace ∧
    (star (U * Z * star V) * (U * M * star U) * (U * Z * star V)).trace =
      (star Z * M * Z).trace ∧
    (star (U * Z * star V) * (U * Z * star V) * (V * Λ * star V)).trace =
      (star Z * Z * Λ).trace := by
  have hU' : ∀ X : Matrix n n ℂ, star U * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hV' : ∀ X : Matrix n n ℂ, star V * (V * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  have e1 : star (U * Z * star V) * (V * Λ * star V) = V * (star Z * (star U * V) * Λ) * star V := by
    simp only [star_mul, star_star, Matrix.mul_assoc]
  have e2 : star (U * Z * star V) * (U * M * star U) * (U * Z * star V) =
      V * (star Z * M * Z) * star V := by
    simp only [star_mul, star_star, Matrix.mul_assoc, hU']
  have e3 : star (U * Z * star V) * (U * Z * star V) * (V * Λ * star V) =
      V * (star Z * Z * Λ) * star V := by
    simp only [star_mul, star_star, Matrix.mul_assoc, hU', hV']
  rw [e1, e2, e3, trace_conj_unitary hV, trace_conj_unitary hV, trace_conj_unitary hV]
  exact ⟨rfl, rfl, rfl⟩

lemma trace_ZTL (Z T : Matrix n n ℂ) (lam : n → ℝ) :
    (star Z * T * diagonal (fun j => (lam j : ℂ))).trace =
      ∑ j, ∑ i, star (Z i j) * T i j * (lam j : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]

lemma trace_ZMZ (Z : Matrix n n ℂ) (mu : n → ℝ) :
    (star Z * diagonal (fun i => (mu i : ℂ)) * Z).trace =
      ∑ j, ∑ i, star (Z i j) * (mu i : ℂ) * Z i j := by
  have h : diagonal (fun i => (mu i : ℂ)) * Z = Matrix.of fun i j => (mu i : ℂ) * Z i j := by
    ext i j; exact Matrix.diagonal_mul _ _ _ _
  rw [Matrix.mul_assoc, h, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply, mul_assoc]

lemma trace_ZZL (Z : Matrix n n ℂ) (lam : n → ℝ) :
    (star Z * Z * diagonal (fun j => (lam j : ℂ))).trace =
      ∑ j, ∑ i, star (Z i j) * Z i j * (lam j : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]

lemma trace_ZDZL (Z : Matrix n n ℂ) (mu lam : n → ℝ) :
    (star Z * diagonal (fun i => (mu i : ℂ)) * Z * diagonal (fun j => (lam j : ℂ))).trace =
      ∑ j, ∑ i, star (Z i j) * (mu i : ℂ) * Z i j * (lam j : ℂ) := by
  have h : star Z * diagonal (fun i => (mu i : ℂ)) = Matrix.of fun j i => star (Z i j) * (mu i : ℂ) := by
    ext j i; rw [Matrix.mul_diagonal, Matrix.star_apply]; rfl
  rw [h, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]

lemma re_szt (z t : ℂ) (r : ℝ) : (star z * t * (r : ℂ)).re = (star z * t).re * r := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im]
  ring

lemma re_star_self (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

lemma re_szz (z : ℂ) (r : ℝ) : (star z * z * (r : ℂ)).re = Complex.normSq z * r := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.normSq_apply]
  ring

lemma re_srz (z : ℂ) (r : ℝ) : (star z * (r : ℂ) * z).re = r * Complex.normSq z := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.normSq_apply]
  ring

lemma re_srzr (z : ℂ) (r q : ℝ) :
    (star z * (r : ℂ) * z * (q : ℂ)).re = r * Complex.normSq z * q := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.normSq_apply]
  ring

/-! ### Spectral data -/

section Eigen

variable {X Y : Matrix n n ℂ}

/-- The eigenvector unitary as a matrix. -/
noncomputable abbrev eU (hX : X.IsHermitian) : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ)

lemma eU_star_mul (hX : X.IsHermitian) : star (eU hX) * eU hX = 1 :=
  Unitary.coe_star_mul_self _

lemma eU_mul_star (hX : X.IsHermitian) : eU hX * star (eU hX) = 1 :=
  Unitary.coe_mul_star_self _

lemma spectral (hX : X.IsHermitian) :
    X = eU hX * diagonal (fun j => (hX.eigenvalues j : ℂ)) * star (eU hX) := by
  conv_lhs => rw [hX.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma mlog_spectral (hX : X.IsHermitian) :
    mlog X = eU hX * diagonal (fun j => (Real.log (hX.eigenvalues j) : ℂ)) * star (eU hX) := by
  rw [mlog, hX.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- Overlap matrix `T = U* V` of the eigenbases of `Y` (rows) and `X` (columns). -/
noncomputable def ovl (hX : X.IsHermitian) (hY : Y.IsHermitian) : Matrix n n ℂ :=
  star (eU hY) * eU hX

lemma sum_normSq_ovl (hX : X.IsHermitian) (hY : Y.IsHermitian) (j : n) :
    ∑ i, Complex.normSq (ovl hX hY i j) = 1 := by
  have hT : star (ovl hX hY) * ovl hX hY = 1 := by
    rw [ovl, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc (eU hY), eU_mul_star,
      Matrix.one_mul, eU_star_mul]
  have h := congrFun (congrFun hT j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h' : ∑ i, ((Complex.normSq (ovl hX hY i j) : ℝ) : ℂ) = 1 := by
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.star_apply, Complex.normSq_eq_conj_mul_self]
    rfl
  exact_mod_cast h'

lemma trace_re_eq_sum (hX : X.IsHermitian) : X.trace.re = ∑ j, hX.eigenvalues j := by
  rw [hX.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp

/-- **Nussbaum–Szkoła representation** of the relative entropy. -/
theorem relEnt_eq_NS (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    relEnt X Y = ∑ i, ∑ j, Complex.normSq (ovl hX hY i j) * hX.eigenvalues j *
      (Real.log (hX.eigenvalues j) - Real.log (hY.eigenvalues i)) := by
  set T := ovl hX hY with hTdef
  have h1 : (X * mlog X).trace.re = ∑ j, hX.eigenvalues j * Real.log (hX.eigenvalues j) := by
    rw [mul_mlog hX, re_trace_cfc hX]
  have hVV : ∀ A : Matrix n n ℂ, eU hX * (star (eU hX) * A) = A := fun A => by
    rw [← Matrix.mul_assoc, eU_mul_star, Matrix.one_mul]
  have h2 : mlog Y * X = eU hX * (star T * diagonal (fun i => (Real.log (hY.eigenvalues i) : ℂ)) *
      T * diagonal (fun j => (hX.eigenvalues j : ℂ))) * star (eU hX) := by
    conv_lhs => rw [spectral hX, mlog_spectral hY]
    rw [hTdef, ovl, star_mul, star_star]
    simp only [Matrix.mul_assoc, hVV]
  rw [relEnt, Matrix.mul_sub, trace_sub, Complex.sub_re, h1, trace_mul_comm X (mlog Y), h2,
    trace_conj_unitary (eU_star_mul hX), trace_ZDZL]
  simp only [Complex.re_sum, re_srzr]
  conv_rhs => rw [Finset.sum_comm]
  have h3 : ∑ j, hX.eigenvalues j * Real.log (hX.eigenvalues j) =
      ∑ j, ∑ i, Complex.normSq (T i j) * (hX.eigenvalues j * Real.log (hX.eigenvalues j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, sum_normSq_ovl hX hY j, one_mul]
  rw [h3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Eigen

/-! ### The functional `ψ_s` and the affine minorants `β_s(W; ·, ·)` -/

section Psi

variable {X Y : Matrix n n ℂ}

lemma eU_cancel (hX : X.IsHermitian) (A : Matrix n n ℂ) : star (eU hX) * (eU hX * A) = A := by
  rw [← Matrix.mul_assoc, eU_star_mul, Matrix.one_mul]

lemma eU_cancel' (hX : X.IsHermitian) (A : Matrix n n ℂ) : eU hX * (star (eU hX) * A) = A := by
  rw [← Matrix.mul_assoc, eU_mul_star, Matrix.one_mul]

/-- `ψ_s(X, Y) = ∑_ij |T_ij|² λ_j² / (μ_i + s λ_j)`. -/
noncomputable def psi (s : ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (ovl hX hY i j) * hX.eigenvalues j ^ 2 /
    (hY.eigenvalues i + s * hX.eigenvalues j)

/-- `β_s(W; X, Y) = 2 Re Tr(W*X) - Re Tr(W*YW) - s Re Tr(W*WX)`, jointly linear in `(X, Y)`. -/
noncomputable def brk (s : ℝ) (W X Y : Matrix n n ℂ) : ℝ :=
  2 * (star W * X).trace.re - (star W * Y * W).trace.re - s * (star W * W * X).trace.re

lemma brk_coord (s : ℝ) (W : Matrix n n ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    brk s W X Y = ∑ j, ∑ i,
      (2 * hX.eigenvalues j * (star ((star (eU hY) * W * eU hX) i j) * ovl hX hY i j).re -
        (hY.eigenvalues i + s * hX.eigenvalues j) *
          Complex.normSq ((star (eU hY) * W * eU hX) i j)) := by
  set Z := star (eU hY) * W * eU hX with hZ
  have hW : W = eU hY * Z * star (eU hX) := by
    rw [hZ]
    simp only [Matrix.mul_assoc, eU_mul_star, Matrix.mul_one, eU_cancel']
  obtain ⟨t1, t2, t3⟩ := traces_coord (eU_star_mul hY) (eU_star_mul hX)
    (diagonal (fun j => (hX.eigenvalues j : ℂ))) (diagonal (fun i => (hY.eigenvalues i : ℂ))) Z
  rw [← spectral hX, ← hW] at t1
  rw [← spectral hY, ← hW] at t2
  rw [← spectral hX, ← hW] at t3
  rw [brk, t1, t2, t3, trace_ZTL, trace_ZMZ, trace_ZZL]
  simp only [Complex.re_sum, re_szt, re_srz, re_szz, re_star_self, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [ovl]
  ring

lemma brk_le_psi {s : ℝ} (hs : 0 ≤ s) (W : Matrix n n ℂ) (hX : X.PosDef) (hY : Y.PosDef) :
    brk s W X Y ≤ psi s hX.1 hY.1 := by
  rw [brk_coord s W hX.1 hY.1]
  conv_rhs => rw [psi, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  have hc : 0 < hY.1.eigenvalues i + s * hX.1.eigenvalues j := by
    have := hY.eigenvalues_pos i
    have := hX.eigenvalues_pos j
    positivity
  refine (term_le (lam := hX.1.eigenvalues j) hc ((star (eU hY.1) * W * eU hX.1) i j)
    (ovl hX.1 hY.1 i j)).trans_eq ?_
  ring

lemma exists_brk_eq {s : ℝ} (hs : 0 ≤ s) (hX : X.PosDef) (hY : Y.PosDef) :
    ∃ W, brk s W X Y = psi s hX.1 hY.1 := by
  set Z : Matrix n n ℂ := Matrix.of fun i j =>
    ((hX.1.eigenvalues j / (hY.1.eigenvalues i + s * hX.1.eigenvalues j) : ℝ) : ℂ) *
      ovl hX.1 hY.1 i j with hZdef
  refine ⟨eU hY.1 * Z * star (eU hX.1), ?_⟩
  have hZ : star (eU hY.1) * (eU hY.1 * Z * star (eU hX.1)) * eU hX.1 = Z := by
    simp only [Matrix.mul_assoc, eU_star_mul, Matrix.mul_one, eU_cancel]
  rw [brk_coord s _ hX.1 hY.1, hZ]
  conv_rhs => rw [psi, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hc : 0 < hY.1.eigenvalues i + s * hX.1.eigenvalues j := by
    have := hY.eigenvalues_pos i
    have := hX.eigenvalues_pos j
    positivity
  simp only [hZdef, Matrix.of_apply]
  rw [term_eq hc]
  ring

lemma brk_sum {ι : Type*} [Fintype ι] (s : ℝ) (W : Matrix n n ℂ) (p : ι → ℝ)
    (X Y : ι → Matrix n n ℂ) :
    brk s W (∑ k, p k • X k) (∑ k, p k • Y k) = ∑ k, p k * brk s W (X k) (Y k) := by
  simp only [brk, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ### Integral representation and joint convexity -/

theorem relEnt_integral (hX : X.PosDef) (hY : Y.PosDef) :
    IntegrableOn (fun s => psi s hX.1 hY.1 - X.trace.re / (1 + s)) (Ioi 0) ∧
      relEnt X Y = ∫ s in Ioi (0 : ℝ), (psi s hX.1 hY.1 - X.trace.re / (1 + s)) := by
  have hfun : (fun s => psi s hX.1 hY.1 - X.trace.re / (1 + s)) = fun s => ∑ i, ∑ j,
      (Complex.normSq (ovl hX.1 hY.1 i j) * hX.1.eigenvalues j) *
        (hX.1.eigenvalues j / (hY.1.eigenvalues i + s * hX.1.eigenvalues j) - 1 / (1 + s)) := by
    funext s
    rw [psi, trace_re_eq_sum hX.1, Finset.sum_div]
    have h : ∑ j, hX.1.eigenvalues j / (1 + s) =
        ∑ i, ∑ j, Complex.normSq (ovl hX.1 hY.1 i j) * hX.1.eigenvalues j / (1 + s) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_div, ← Finset.sum_mul, sum_normSq_ovl, one_mul]
    rw [h, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint : ∀ i j, IntegrableOn (fun s : ℝ =>
      (Complex.normSq (ovl hX.1 hY.1 i j) * hX.1.eigenvalues j) *
        (hX.1.eigenvalues j / (hY.1.eigenvalues i + s * hX.1.eigenvalues j) - 1 / (1 + s)))
        (Ioi 0) := fun i j =>
    (scalar_integral (hX.eigenvalues_pos j) (hY.eigenvalues_pos i)).1.const_mul _
  rw [hfun]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j),
    relEnt_eq_NS hX.1 hY.1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, (scalar_integral (hX.eigenvalues_pos j) (hY.eigenvalues_pos i)).2]

/-- **Joint convexity of the Umegaki relative entropy** (Lindblad 1974),
for positive definite matrices and arbitrary nonnegative weights. -/
theorem relEnt_jointly_convex {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ k, 0 ≤ p k)
    (X Y : ι → Matrix n n ℂ) (hX : ∀ k, (X k).PosDef) (hY : ∀ k, (Y k).PosDef)
    (hXm : (∑ k, p k • X k).PosDef) (hYm : (∑ k, p k • Y k).PosDef) :
    relEnt (∑ k, p k • X k) (∑ k, p k • Y k) ≤ ∑ k, p k * relEnt (X k) (Y k) := by
  obtain ⟨hint_m, heq_m⟩ := relEnt_integral hXm hYm
  have hk := fun k => relEnt_integral (hX k) (hY k)
  have hrhs : ∑ k, p k * relEnt (X k) (Y k) = ∫ s in Ioi (0 : ℝ),
      ∑ k, p k * (psi s (hX k).1 (hY k).1 - (X k).trace.re / (1 + s)) := by
    rw [integral_finsetSum _ (fun k _ => ((hk k).1.const_mul (p k)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, ← (hk k).2]
  rw [heq_m, hrhs]
  refine setIntegral_mono_on hint_m
    (integrable_finsetSum _ fun k _ => (hk k).1.const_mul (p k)) measurableSet_Ioi
    fun s hs => ?_
  have hs0 : 0 ≤ s := le_of_lt (mem_Ioi.mp hs)
  obtain ⟨W, hW⟩ := exists_brk_eq hs0 hXm hYm
  have htr : (∑ k, p k • X k).trace.re = ∑ k, p k * (X k).trace.re := by
    simp only [trace_sum, trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul]
  rw [← hW, brk_sum, htr, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := brk_le_psi hs0 W (hX k) (hY k)
  have h2 := mul_le_mul_of_nonneg_left h1 (hp k)
  calc p k * brk s W (X k) (Y k) - p k * (X k).trace.re / (1 + s)
      ≤ p k * psi s (hX k).1 (hY k).1 - p k * (X k).trace.re / (1 + s) := by linarith
    _ = p k * (psi s (hX k).1 (hY k).1 - (X k).trace.re / (1 + s)) := by ring

end Psi

end CESC
