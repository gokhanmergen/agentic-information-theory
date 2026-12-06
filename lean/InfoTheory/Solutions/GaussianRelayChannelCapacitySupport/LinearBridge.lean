import InfoTheory.Known.Certificates.GaussianRelayChannelCapacity
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Support for the unit-gain Gaussian relay linear converse

The scalar log inequality controls the excess rate in each eigendirection and yields the
log-determinant bound for a strictly causal relay signal matrix. The operational comparison
takes an explicit linear achievability bound as a hypothesis.
-/

open scoped BigOperators ENNReal
open Matrix

namespace InfoTheory.GaussianRelayLinearBridge

private theorem two_log_le_sub_inv {t : ℝ} (ht : 1 ≤ t) :
    2 * Real.log t ≤ t - t⁻¹ := by
  let f : ℝ → ℝ := fun x => x - x⁻¹ - 2 * Real.log x
  have hpos {x : ℝ} (hx : x ∈ Set.Ici (1 : ℝ)) : 0 < x :=
    lt_of_lt_of_le zero_lt_one hx
  have hd {x : ℝ} (hx : x ∈ Set.Ici (1 : ℝ)) :
      HasDerivAt f (1 - (-(x ^ 2)⁻¹) - 2 * x⁻¹) x := by
    convert (((hasDerivAt_id x).sub (hasDerivAt_inv (hpos hx).ne')).sub
      ((Real.hasDerivAt_log (hpos hx).ne').const_mul 2)) using 1
    rfl
  have hmon : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ))
    · exact fun x hx => (hd hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := hpos (interior_subset hx)
      rw [(hd (interior_subset hx)).deriv]
      have h : 1 - (-(x ^ 2)⁻¹) - 2 * x⁻¹ = (x - 1)^2 / x^2 := by
        field_simp
        ring
      rw [h]
      positivity
  have hk := hmon (by simp : (1 : ℝ) ∈ Set.Ici 1) ht ht
  simpa [f, sub_nonneg] using hk

/-- The scalar excess rate is bounded by the log-determinant penalty of its gain. -/
theorem log_one_add_mul_sub_le {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    Real.log (1 + t * s) - s ≤ t - 1 - Real.log t := by
  have hts : 0 < 1 + t * s := by positivity
  by_cases ht' : t ≤ 1
  · have h1 := Real.log_le_sub_one_of_pos hts
    have h2 := mul_le_mul_of_nonneg_right ht' hs
    have h3 := Real.log_le_sub_one_of_pos ht
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hts ht)
    rw [Real.log_div hts.ne' ht.ne'] at h
    have hden : (1 + t * s) / t = t⁻¹ + s := by field_simp
    rw [hden] at h
    have hlog := two_log_le_sub_inv (le_of_lt (lt_of_not_ge ht'))
    linarith

/-- Summing the scalar estimate cancels the log penalty for determinant-one gains. -/
theorem sum_log_one_add_mul_le {n : Type*} [Fintype n] (t s : n → ℝ)
    (ht : ∀ i, 0 < t i) (hs : ∀ i, 0 ≤ s i) (hprod : ∏ i, t i = 1) :
    (∑ i, Real.log (1 + t i * s i)) ≤ (∑ i, s i) + (∑ i, (t i - 1)) := by
  classical
  have hsum : ∑ i, Real.log (t i) = 0 := by
    rw [← Real.log_prod (fun i _ => (ht i).ne'), hprod, Real.log_one]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    log_one_add_mul_sub_le (ht i) (hs i))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum, sub_zero] at h
  linarith

private theorem log_det_le_trace_sub_card {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    Real.log A.det ≤ A.trace - (Fintype.card n : ℝ) := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (hA.eigenvalues_pos i).ne')]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Real.log_le_sub_one_of_pos (hA.eigenvalues_pos i))
  simpa [Finset.sum_sub_distrib] using h

/-- Logarithmic Hadamard bound for a positive definite real matrix. -/
theorem log_det_le_sum_log_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    Real.log A.det ≤ ∑ i, Real.log (A i i) := by
  let w : n → ℝ := fun i => (Real.sqrt (A i i))⁻¹
  let N := Matrix.diagonal w
  have hw (i : n) : 0 < w i := inv_pos.mpr (Real.sqrt_pos.2 hA.diag_pos)
  have hn : IsUnit N := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (by simpa [N] using
      (Finset.prod_pos (s := Finset.univ) (fun i _ => hw i)).ne')
  let C := N * A * N
  have hC : C.PosDef := by
    have hc := hn.posDef_star_right_conjugate_iff.mpr hA
    simpa [C, N, Matrix.star_eq_conjTranspose] using hc
  have hdiag (i : n) : C i i = 1 := by
    have hra : 0 < A i i := hA.diag_pos
    have hrs : 0 < Real.sqrt (A i i) := Real.sqrt_pos.2 hra
    simp only [C, N, Matrix.mul_diagonal, Matrix.diagonal_mul, w]
    field_simp
    nlinarith [Real.sq_sqrt hra.le]
  have htrace : C.trace = (Fintype.card n : ℝ) := by
    simp [Matrix.trace, Matrix.diag, hdiag]
  have hlogC : Real.log C.det ≤ 0 := by
    simpa [htrace] using log_det_le_trace_sub_card hC
  have hw_sq (i : n) : w i * w i * A i i = 1 := by
    have hra : 0 < A i i := hA.diag_pos
    have hrs : 0 < Real.sqrt (A i i) := Real.sqrt_pos.2 hra
    simp only [w]
    field_simp
    nlinarith [Real.sq_sqrt hra.le]
  have hdet : C.det * (∏ i, A i i) = A.det := by
    calc
      C.det * (∏ i, A i i) = A.det * (∏ i, w i * w i * A i i) := by
        simp only [C, N, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_mul_distrib]
        ring
      _ = A.det := by simp [hw_sq]
  have hprod : 0 < ∏ i, A i i := Finset.prod_pos fun i _ => hA.diag_pos
  calc
    Real.log A.det = Real.log C.det + Real.log (∏ i, A i i) := by
      rw [← hdet, Real.log_mul hC.det_pos.ne' hprod.ne']
    _ ≤ ∑ i, Real.log (A i i) := by
      rw [Real.log_prod (fun i _ => (hA.diag_pos (i := i)).ne')]
      linarith

open Unitary in
/-- The log-determinant estimate for a determinant-one signal matrix.
The relay noise can be discarded before this estimate is applied. -/
theorem log_det_one_add_mul_covariance_le {n : Type*} [Fintype n] [DecidableEq n]
    (A cov : Matrix n n ℝ) (hdet : A.det = 1) (hcov : cov.PosSemidef) :
    Real.log (1 + A * cov * star A).det ≤
      cov.trace + (star A * A).trace - (Fintype.card n : ℝ) := by
  let G := star A * A
  have ha : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by simp [hdet])
  have hg : G.PosDef := by
    simpa [G] using ha.posDef_star_left_conjugate_iff.mpr
      (Matrix.PosDef.one : (1 : Matrix n n ℝ).PosDef)
  have hgd : G.det = 1 := by
    simp [G, Matrix.det_mul, Matrix.star_eq_conjTranspose, hdet]
  let t := hg.isHermitian.eigenvalues
  have ht (i : n) : 0 < t i := hg.eigenvalues_pos i
  have hprod : ∏ i, t i = 1 := by
    simpa [t] using (hg.isHermitian.det_eq_prod_eigenvalues.symm.trans hgd)
  have hlogt : ∑ i, Real.log (t i) = 0 := by
    rw [← Real.log_prod (fun i _ => (ht i).ne'), hprod, Real.log_one]
  let U := hg.isHermitian.eigenvectorUnitary
  let φ := conjStarAlgAut ℝ (Matrix n n ℝ) (star U)
  let B := φ cov
  have hb : B.PosSemidef := by
    change (φ cov).PosSemidef
    rw [show φ cov = star (U : Matrix n n ℝ) * cov * ↑U by
      simp [φ, coe_star]]
    exact (isUnit_coe.posSemidef_star_left_conjugate_iff).mpr hcov
  have hbtrace : B.trace = cov.trace := by
    change (φ cov).trace = _
    rw [show φ cov = star (U : Matrix n n ℝ) * cov * ↑U by
      simp [φ, coe_star]]
    rw [Matrix.trace_mul_cycle, ← coe_star, coe_mul_star_self, one_mul]
  have hφdet (X : Matrix n n ℝ) : (φ X).det = X.det := by
    rw [show φ X = (star U : Matrix n n ℝ) * X * ↑U by
      simp [φ]]
    have hu := congrArg Matrix.det (coe_star_mul_self U)
    rw [Matrix.det_mul, Matrix.det_one] at hu
    simp only [Matrix.det_mul]
    linear_combination X.det * hu
  let C := B + Matrix.diagonal (fun i => (t i)⁻¹)
  have hc : C.PosDef := by
    exact (Matrix.posDef_diagonal_iff.mpr (fun i => inv_pos.mpr (ht i))).posSemidef_add hb
  have hφG : φ G = Matrix.diagonal t := by
    simpa [φ, U, t] using hg.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hmul : Matrix.diagonal t * Matrix.diagonal (fun i => (t i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ (ht _).ne']
  have hφ : φ (1 + G * cov) = Matrix.diagonal t * C := by
    rw [map_add, map_one, map_mul, hφG]
    simp only [C, B, Matrix.mul_add, hmul, add_comm]
  have hdet_eq : (1 + A * cov * star A).det = C.det := by
    calc
      (1 + A * cov * star A).det = (1 + G * cov).det := by
        rw [Matrix.det_one_add_mul_comm (A * cov) (star A), ← Matrix.mul_assoc]
      _ = (φ (1 + G * cov)).det := (hφdet _).symm
      _ = C.det := by simp [hφ, Matrix.det_mul, hprod]
  let s : n → ℝ := fun i => B i i
  have hs (i : n) : 0 ≤ s i := hb.diag_nonneg
  have hdiag (i : n) : Real.log (C i i) = Real.log (1 + t i * s i) - Real.log (t i) := by
    have heq : C i i = (1 + t i * s i) / t i := by
      simp only [C, Matrix.add_apply, Matrix.diagonal_apply_eq, s]
      field_simp [(ht i).ne']
      ring
    have hp : 0 < 1 + t i * s i := by have := ht i; have := hs i; positivity
    rw [heq, Real.log_div hp.ne' (ht i).ne']
  rw [hdet_eq]
  calc
    Real.log C.det ≤ ∑ i, Real.log (C i i) := log_det_le_sum_log_diag hc
    _ = ∑ i, Real.log (1 + t i * s i) := by
      simp_rw [hdiag, Finset.sum_sub_distrib, hlogt, sub_zero]
    _ ≤ (∑ i, s i) + (∑ i, (t i - 1)) := sum_log_one_add_mul_le t s ht hs hprod
    _ = cov.trace + G.trace - (Fintype.card n : ℝ) := by
      rw [← hbtrace, hg.isHermitian.trace_eq_sum_eigenvalues, Finset.sum_sub_distrib]
      simp [s, t, Matrix.trace, Matrix.diag, add_sub_assoc]

/-- Deterministic upper bound for the unit-gain strictly causal linear signal matrix. -/
theorem linearRelay_logDet_le {n : ℕ} (D cov : Matrix (Fin n) (Fin n) ℝ)
    (hD : ∀ i j, i ≤ j → D i j = 0) (hcov : cov.PosSemidef) :
    Real.log (1 + (1 + D) * cov * star (1 + D)).det ≤
      cov.trace + (D * star D).trace := by
  have hdiag (i : Fin n) : D i i = 0 := hD i i le_rfl
  have htri : (1 + D).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [hD i j hij.le, Matrix.one_apply_ne hij.ne]
  have hdet : (1 + D).det = 1 := by
    simp [Matrix.det_of_isLowerTriangular _ htri, Matrix.add_apply, hdiag]
  have hz : D.trace = 0 := by simp [Matrix.trace, Matrix.diag, hdiag]
  have htrace : (star (1 + D) * (1 + D)).trace =
      (n : ℝ) + (D * star D).trace := by
    simp [star_add, add_mul, mul_add, Matrix.trace_add, hz, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm D Dᵀ]
  have h := log_det_one_add_mul_covariance_le (1 + D) cov hdet hcov
  rw [htrace, Fintype.card_fin] at h
  linarith

open InfoTheory.Problems.GaussianRelayChannelCapacity
open InfoTheory.Known.Certificates.GaussianRelayChannelCapacity

/-- The frozen linear relay predicate gives the strictly lower-triangular signal matrix. -/
theorem relayMatrix_of_isLinearRelay {n : ℕ}
    {relay : ∀ i : Fin n, (Fin i.1 → ℝ) → ℝ} (hlin : IsLinearRelay relay) :
    ∃ D : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, i ≤ j → D i j = 0) ∧
      ∀ (y : Fin n → ℝ) (i : Fin n), (D *ᵥ y) i =
        relay i (fun j => y ⟨j.1, Nat.lt_trans j.2 i.2⟩) := by
  obtain ⟨coef, hcoef⟩ := hlin
  let D : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if h : j.val < i.val then coef i ⟨j.val, h⟩ else 0
  refine ⟨D, ?_, ?_⟩
  · intro i j hij
    exact dite_eq_right (not_lt_of_ge hij)
  · intro y i
    rw [hcoef, Matrix.mulVec, dotProduct]
    calc
      (∑ j : Fin n, D i j * y j) =
          ∑ j : Fin i.1, D i (Fin.castLE i.2.le j) * y (Fin.castLE i.2.le j) := by
        symm
        apply Finset.sum_bij_ne_zero (fun j _ _ => Fin.castLE i.2.le j)
        · intro j hj hne
          exact Finset.mem_univ _
        · intro j₁ hj₁ hne₁ j₂ hj₂ hne₂ heq
          exact Fin.ext (congrArg (fun x : Fin n => x.val) heq)
        · intro j hj hne
          have hj' : j.val < i.val := by
            by_contra hn
            apply hne
            change (if h : j.val < i.val then coef i ⟨j.val, h⟩ else 0) * y j = 0
            rw [dite_eq_right hn, zero_mul]
          refine ⟨⟨j.val, hj'⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
          simpa using hne
        · intro j hj hne
          rfl
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        change (if h : j.val < i.val then coef i ⟨j.val, h⟩ else 0) *
            y (Fin.castLE i.2.le j) = _
        rw [dite_eq_left j.isLt]
        rfl

/-- Turn an operational linear rate bound into the exact linear energy infimum. -/
theorem linearEnergy_eq_of_rateBound
    (hbound : ∀ P₁ P₂ R : ℝ, 0 < P₁ → 0 < P₂ → 0 < R →
      IsGaussianRelayAchievable true 1 1 1 P₁ P₂ R → (2 * Real.log 2) * R ≤ P₁ + P₂) :
    gaussianRelayMinEnergyPerBit true 1 1 1 = ENNReal.ofReal (2 * Real.log 2) := by
  refine le_antisymm minEnergyPerBit_linear_le ?_
  unfold gaussianRelayMinEnergyPerBit
  refine le_sInf ?_
  rintro e ⟨P₁, P₂, R, hP₁, hP₂, hR, hach, rfl⟩
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hR).mpr (hbound P₁ P₂ R hP₁ hP₂ hR hach))

/-- Comparing an achievable nonlinear operating point with a linear rate bound yields the gap. -/
theorem strictEnergyGap_of_achievable_rateBound
    {P₁ P₂ R : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hR : 0 < R)
    (hach : IsGaussianRelayAchievable false 1 1 1 P₁ P₂ R)
    (hsaving : P₁ + P₂ < (2 * Real.log 2) * R)
    (hbound : ∀ Q₁ Q₂ S : ℝ, 0 < Q₁ → 0 < Q₂ → 0 < S →
      IsGaussianRelayAchievable true 1 1 1 Q₁ Q₂ S → (2 * Real.log 2) * S ≤ Q₁ + Q₂) :
    gaussianRelayMinEnergyPerBit false 1 1 1 < gaussianRelayMinEnergyPerBit true 1 1 1 := by
  rw [linearEnergy_eq_of_rateBound hbound]
  have hpoint : gaussianRelayMinEnergyPerBit false 1 1 1 ≤ ENNReal.ofReal ((P₁ + P₂) / R) :=
    sInf_le ⟨P₁, P₂, R, hP₁, hP₂, hR, hach, rfl⟩
  exact hpoint.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    ((div_lt_iff₀ hR).mpr hsaving))

open Lean Elab Command in
run_cmd do
  for result in [``log_one_add_mul_sub_le, ``sum_log_one_add_mul_le,
      ``log_det_le_sum_log_diag, ``log_det_one_add_mul_covariance_le,
      ``linearRelay_logDet_le, ``relayMatrix_of_isLinearRelay, ``linearEnergy_eq_of_rateBound,
      ``strictEnergyGap_of_achievable_rateBound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "unexpected axioms in {result}: {extra}"

end InfoTheory.GaussianRelayLinearBridge
