import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDDerivative
import Mathlib.Analysis.Matrix.Order

open Matrix
open scoped Matrix ComplexOrder MatrixOrder Topology
open InfoTheory

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Classical Fisher information of a finite measurement at a state and
its tangent. Outcomes of probability zero contribute zero to the sum. -/
noncomputable def finiteMeasurementInformation (ρ A : Matrix ι ι ℂ)
    (P : κ → Matrix ι ι ℂ) : ℝ :=
  ∑ k, (A * P k).trace.re^2 / (ρ * P k).trace.re

private theorem nonneg_re_trace_of_posSemidef_product
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let S := CFC.sqrt B
  have hSS : S*S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hS : Sᴴ = S := (CFC.sqrt_nonneg B).isSelfAdjoint
  rw [← hSS, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have h := (hA.conjTranspose_mul_mul_same S).trace_nonneg
  rw [hS] at h
  exact (Complex.le_def.mp h).1

private theorem measurement_outcome_quadratic_nonneg
    {ρ A L P : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hL : IsSLD ρ A L)
    (hP : P.PosSemidef) (t : ℝ) :
    0 ≤ ((L * ρ * L) * P).trace.re - 2 * t * (A * P).trace.re +
      t ^ 2 * (ρ * P).trace.re := by
  have htwo : L*ρ + ρ*L = (2 : ℂ) • A := by
    rw [hL.2, smul_smul, show (2:ℂ)*(1/2) = 1 by norm_num, one_smul, add_comm]
  let X := L-(t : ℂ) • 1
  have hX : X.IsHermitian := by
    change (L-(t : ℂ) • 1)ᴴ = _
    simp [X, hL.1.eq]
  have h := hρ.conjTranspose_mul_mul_same X
  rw [hX.eq] at h
  have htr := nonneg_re_trace_of_posSemidef_product h hP
  have hexp : X*ρ*X = L*ρ*L - (t : ℂ) • (L*ρ + ρ*L) + ((t^2 : ℝ) : ℂ) • ρ := by
    dsimp [X]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_sub, smul_add, smul_smul, pow_two]
    abel
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [hexp, htwo, smul_smul, h2, ← Complex.ofReal_mul] at htr
  simpa only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Complex.add_re, Complex.sub_re,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_comm t 2] using htr

/-- The probability tangent of a null outcome of a positive measurement is zero. -/
theorem measurement_tangent_zero_of_probability_zero
    {ρ A L P : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hL : IsSLD ρ A L)
    (hP : P.PosSemidef) (hp : (ρ * P).trace.re = 0) :
    (A * P).trace.re = 0 := by
  by_contra ha
  let a := (A * P).trace.re
  let q := ((L * ρ * L) * P).trace.re
  have h := measurement_outcome_quadratic_nonneg hρ hL hP ((q + 1) / (2 * a))
  change 0 ≤ q - 2 * ((q + 1) / (2 * a)) * a +
    ((q + 1) / (2 * a)) ^ 2 * (ρ * P).trace.re at h
  have hcancel : 2 * ((q + 1) / (2 * a)) * a = q + 1 := by
    field_simp [show a ≠ 0 from ha]
  rw [hp, mul_zero, add_zero, hcancel] at h
  linarith

private theorem measurement_outcome_information_le
    {ρ A L P : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hL : IsSLD ρ A L)
    (hP : P.PosSemidef) :
    (A * P).trace.re ^ 2 / (ρ * P).trace.re ≤ ((L * ρ * L) * P).trace.re := by
  let p := (ρ * P).trace.re
  let a := (A * P).trace.re
  let q := ((L * ρ * L) * P).trace.re
  have hp : 0 ≤ p := nonneg_re_trace_of_posSemidef_product hρ hP
  change a ^ 2 / p ≤ q
  rcases hp.eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]
    simpa [q] using
      measurement_outcome_quadratic_nonneg hρ hL hP 0
  have h := measurement_outcome_quadratic_nonneg hρ hL hP (a / p)
  change 0 ≤ q - 2 * (a / p) * a + (a / p) ^ 2 * p at h
  have heq : q - 2 * (a / p) * a + (a / p) ^ 2 * p = q - a ^ 2 / p := by
    field_simp [hpos.ne']
    ring
  rw [heq] at h
  exact sub_nonneg.mp h

/-- The finite-outcome Fisher information bound of Braunstein and Caves,
Phys. Rev. Lett. 72(22), 1994, pp. 3440–3441, equations (5), (6), and (17)–(24).
The proof uses positivity of a quadratic in each outcome. -/
theorem finite_measurement_information_le_sld
    {ρ A L : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hL : IsSLD ρ A L)
    (P : κ → Matrix ι ι ℂ) (hP : ∀ k, (P k).PosSemidef) (hsum : ∑ k, P k = 1) :
    finiteMeasurementInformation ρ A P ≤ sldInformation ρ L := by
  unfold finiteMeasurementInformation
  calc
    _ ≤ ∑ k, ((L*ρ*L)*P k).trace.re :=
      Finset.sum_le_sum fun k _ => measurement_outcome_information_le hρ hL (hP k)
    _ = ((L*ρ*L)*(∑ k, P k)).trace.re := by
      rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    _ = _ := by
      rw [hsum, Matrix.mul_one, Matrix.trace_mul_cycle, Matrix.trace_mul_comm (L * L) ρ, sldInformation]

/-- Finite-outcome quantum Cramér–Rao inequality for centered estimator
values with unit local slope. The conclusion also shows positive SLD
information whenever the unit-slope constraint can be met. -/
theorem finite_measurement_cramer_rao
    {ρ A L : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hL : IsSLD ρ A L)
    (P : κ → Matrix ι ι ℂ) (hP : ∀ k, (P k).PosSemidef) (hsum : ∑ k, P k = 1)
    (z : κ → ℝ) (hslope : (∑ k, (A * P k).trace.re * z k) = 1) :
    0 < sldInformation ρ L ∧
      (sldInformation ρ L)⁻¹ ≤ ∑ k, (ρ * P k).trace.re * (z k) ^ 2 := by
  let p k := (ρ * P k).trace.re
  let a k := (A * P k).trace.re
  have hp k : 0 ≤ p k := nonneg_re_trace_of_posSemidef_product hρ (hP k)
  have hterm (k : κ) : (a k * z k) ^ 2 ≤ p k * (z k) ^ 2 * (a k ^ 2 / p k) := by
    by_cases h : p k = 0
    · have ha : a k = 0 := measurement_tangent_zero_of_probability_zero hρ hL (hP k) h
      simp [h, ha]
    · apply le_of_eq
      field_simp [h]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun k _ => mul_nonneg (hp k) (sq_nonneg (z k)))
    (fun k _ => div_nonneg (sq_nonneg (a k)) (hp k))
    (fun k _ => hterm k)
  change (∑ k, a k * z k) ^ 2 ≤ (∑ k, p k * (z k) ^ 2) *
    finiteMeasurementInformation ρ A P at h
  change (∑ k, a k * z k) = 1 at hslope
  rw [hslope, one_pow] at h
  have hv : 0 ≤ ∑ k, p k * (z k) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (sq_nonneg (z k))
  have hQ := h.trans (mul_le_mul_of_nonneg_left
    (finite_measurement_information_le_sld hρ hL P hP hsum) hv)
  have hpos : 0 < sldInformation ρ L := by
    by_contra! hnonpos
    exact (not_le_of_gt zero_lt_one) (hQ.trans (mul_nonpos_of_nonneg_of_nonpos hv hnonpos))
  refine ⟨hpos, ?_⟩
  rw [← one_div]
  exact (div_le_iff₀ hpos).2 hQ

omit [DecidableEq ι] in
private theorem measurement_outcome_eigen_eq
    {ρ A L P : Matrix ι ι ℂ} (hL : IsSLD ρ A L) {s : ℝ}
    (hLP : L*P = (s : ℂ) • P) (hPL : P*L = (s : ℂ) • P) :
    (A*P).trace.re^2 / (ρ*P).trace.re = ((L*ρ*L)*P).trace.re := by
  have ht₁ : (ρ*L*P).trace = (s : ℂ) * (ρ*P).trace := by
    rw [Matrix.mul_assoc, hLP, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have ht₂ : (L*ρ*P).trace = (s : ℂ) * (ρ*P).trace := by
    rw [Matrix.trace_mul_cycle, hPL, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm P ρ]
  have halg₁ : (A*P).trace = (s : ℂ) * (ρ*P).trace := by
    rw [hL.2, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
      ht₁, ht₂, smul_eq_mul]
    ring
  have halg₂ : ((L*ρ*L)*P).trace = ((s^2 : ℝ) : ℂ) * (ρ*P).trace := by
    rw [Matrix.mul_assoc (L*ρ) L P, hLP, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      ht₂, Complex.ofReal_pow]
    ring
  rw [halg₁, halg₂]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  by_cases hp : (ρ*P).trace.re = 0
  · simp [hp]
  · field_simp

/-- A measurement that resolves the SLD into eigenspaces attains the bound. -/
theorem finite_measurement_information_eq_sld_of_eigen
    {ρ A L : Matrix ι ι ℂ} (hL : IsSLD ρ A L)
    (P : κ → Matrix ι ι ℂ) (hsum : ∑ k, P k = 1)
    (s : κ → ℝ)
    (hLP : ∀ k, L*P k = (s k : ℂ) • P k)
    (hPL : ∀ k, P k*L = (s k : ℂ) • P k) :
    finiteMeasurementInformation ρ A P = sldInformation ρ L := by
  unfold finiteMeasurementInformation
  simp_rw [measurement_outcome_eigen_eq hL (hLP _) (hPL _)]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hsum, Matrix.mul_one,
    Matrix.trace_mul_cycle, Matrix.trace_mul_comm (L * L) ρ, sldInformation]

open InfoTheory.PaperProofs.MutualInformationSharpContinuity

/-- The spectral projectors of the SLD give an attaining measurement, as in
Braunstein and Caves, Phys. Rev. Lett. 72(22), 1994, p. 3442, equation (28)
and the paragraph preceding it. There is one outcome per basis vector. -/
theorem exists_finite_measurement_information_eq_sld {n : ℕ}
    {ρ A L : Matrix (Fin n) (Fin n) ℂ} (hL : IsSLD ρ A L) :
    ∃ P : Fin n → Matrix (Fin n) (Fin n) ℂ, (∀ k, (P k).PosSemidef) ∧
      (∑ k, P k) = 1 ∧ finiteMeasurementInformation ρ A P = sldInformation ρ L := by
  classical
  let U := eU hL.1
  let s := hL.1.eigenvalues
  let D := Matrix.diagonal fun i => (s i : ℂ)
  let E := fun k : Fin n => Matrix.diagonal (fun i => if i = k then (1:ℂ) else 0)
  let P := fun k => U * E k * Uᴴ
  have hU : Uᴴ * U = 1 := eU_conj_mul hL.1
  have hU' : U * Uᴴ = 1 := eU_mul_conj hL.1
  have hspec : L = U*D*Uᴴ := spectral_eq hL.1
  have hlocal₁ (k : Fin n) : D * E k = (s k : ℂ) • E k := by
    unfold D E
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hik : i = k <;> simp [hik]
    · simp [hij]
  have hlocal₂ (k : Fin n) : E k * D = (s k : ℂ) • E k := by
    unfold D E
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hik : i = k <;> simp [hik]
    · simp [hij]
  have hconj_mul (X Y : Matrix (Fin n) (Fin n) ℂ) :
      (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := by
    calc
      (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * ((Uᴴ * U) * Y)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by simp [hU]
  have hP (k : Fin n) : (P k).PosSemidef :=
    (Matrix.posSemidef_diagonal_iff.mpr (fun i => by
      split_ifs <;> simp)).mul_mul_conjTranspose_same U
  have hEsum : ∑ k, E k = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [E, Matrix.sum_apply]
    · simp [E, Matrix.sum_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  have hsum : ∑ k, P k = 1 := by
    simp only [P, ← Finset.sum_mul, ← Finset.mul_sum, hEsum, Matrix.mul_one, hU']
  have hLP (k : Fin n) : L*P k = (s k : ℂ) • P k := by
    rw [hspec]
    change (U*D*Uᴴ)*(U*E k*Uᴴ) = _
    rw [hconj_mul, hlocal₁, Matrix.mul_smul, Matrix.smul_mul]
  have hPL (k : Fin n) : P k*L = (s k : ℂ) • P k := by
    rw [hspec]
    change (U*E k*Uᴴ)*(U*D*Uᴴ) = _
    rw [hconj_mul, hlocal₂, Matrix.mul_smul, Matrix.smul_mul]
  exact ⟨P, hP, hsum, finite_measurement_information_eq_sld_of_eigen hL P hsum s hLP hPL⟩

/-- The SLD value is the maximum over all finite measurements. The optimum
has at most as many outcomes as the dimension of the state space. -/
theorem finite_measurement_information_isGreatest {n : ℕ}
    {ρ A L : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef) (hL : IsSLD ρ A L) :
    IsGreatest {v : ℝ | ∃ (m : ℕ) (P : Fin m → Matrix (Fin n) (Fin n) ℂ),
      (∀ k, (P k).PosSemidef) ∧ (∑ k, P k) = 1 ∧ v = finiteMeasurementInformation ρ A P}
      (sldInformation ρ L) := by
  obtain ⟨P, hP, hsum, heq⟩ := exists_finite_measurement_information_eq_sld hL
  refine ⟨⟨n, P, hP, hsum, heq.symm⟩, ?_⟩
  rintro v ⟨m, M, hM, htotal, rfl⟩
  exact finite_measurement_information_le_sld hρ hL M hM htotal

private theorem measurement_probability_hasDerivAt {n : ℕ}
    (ρ : ℝ → DensityMatrix n) (t : ℝ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, HasDerivAt (fun s => (ρ s).mat i j) (A i j) t)
    (P : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun s => ((ρ s).mat * P).trace.re) (A * P).trace.re t := by
  apply Complex.reCLM.hasFDerivAt.comp_hasDerivAt
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  simpa [smul_eq_mul, mul_comm] using (hA i j).fun_const_smul (P j i)

/-- For a differentiable density-state path and a locally unbiased estimator
from a finite POVM, the variance is bounded below by the reciprocal SLD
information. This is the finite-outcome, single-copy form of Braunstein and
Caves, Phys. Rev. Lett. 72(22), 1994, equations (11)–(14) and (24). -/
theorem finite_povm_unbiased_variance_bound {n : ℕ}
    (ρ : ℝ → DensityMatrix n) (t : ℝ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, HasDerivAt (fun s => (ρ s).mat i j) (A i j) t)
    (P : κ → Matrix (Fin n) (Fin n) ℂ) (hP : ∀ k, (P k).PosSemidef) (hsum : ∑ k, P k = 1)
    (estimate : κ → ℝ)
    (hunbiased : ∀ᶠ s in 𝓝 t, (∑ k, ((ρ s).mat * P k).trace.re * estimate k) = s) :
    ∃ L, IsSLD (ρ t).mat A L ∧ 0 < sldInformation (ρ t).mat L ∧
      (sldInformation (ρ t).mat L)⁻¹ ≤ ∑ k, ((ρ t).mat * P k).trace.re * (estimate k - t) ^ 2 := by
  obtain ⟨L, hL⟩ := exists_sld_of_density_derivative ρ t hA
  let z k := estimate k - t
  have hprob (s : ℝ) : ∑ k, ((ρ s).mat * P k).trace.re = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hsum, Matrix.mul_one, (ρ s).trace_one]
    norm_num
  have hd : HasDerivAt (fun s => ∑ k, ((ρ s).mat * P k).trace.re * z k)
      (∑ k, (A * P k).trace.re * z k) t := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (measurement_probability_hasDerivAt ρ t hA (P k)).mul_const (z k)
  have he : (fun s => ∑ k, ((ρ s).mat * P k).trace.re * z k) =ᶠ[𝓝 t] fun s => s - t := by
    filter_upwards [hunbiased] with s hs
    simp only [z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, hprob, one_mul]
  have hslope : ∑ k, (A * P k).trace.re * z k = 1 :=
    hd.unique (((hasDerivAt_id t).sub_const t).congr_of_eventuallyEq he)
  exact ⟨L, hL, finite_measurement_cramer_rao (ρ t).posSemidef hL P hP hsum z hslope⟩

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
