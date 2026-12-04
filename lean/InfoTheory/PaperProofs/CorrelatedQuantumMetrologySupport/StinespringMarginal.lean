import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.ControlledTangent
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! A finite retained output can be represented by a finite row of vectors in
an arbitrary environment. Its marginal QFI is bounded by the perpendicular
tangent norm of the purification. -/

open InfoTheory
open scoped BigOperators ComplexOrder InnerProductSpace InnerProduct Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Rows of a pure vector relative to an orthonormal basis of the retained
finite subsystem. Each row is an environment vector. -/
abbrev PurificationRows (ι : Type*) (E : Type*) := PiLp 2 (fun _ : ι => E)

/-- The reduced cross operator of two vectors with a finite retained subsystem. -/
def purificationCross (u v : PurificationRows ι E) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ⟪v j, u i⟫_ℂ

/-- The density operator's tangent under tracing out the environment. -/
def purificationMarginalTangent (u w : PurificationRows ι E) : Matrix ι ι ℂ :=
  purificationCross w u + purificationCross u w

/-- Matrix action on the retained rows. -/
def purificationRowAction (L : Matrix ι ι ℂ)
    (u : PurificationRows ι E) : PurificationRows ι E :=
  WithLp.toLp 2 fun i => ∑ j, L i j • u j

@[simp] theorem purificationRowAction_apply (L : Matrix ι ι ℂ)
    (u : PurificationRows ι E) (i : ι) :
    purificationRowAction L u i = ∑ j, L i j • u j := rfl

private theorem rowAction_mul (L M : Matrix ι ι ℂ) (u : PurificationRows ι E) :
    purificationRowAction (L * M) u =
      purificationRowAction L (purificationRowAction M u) := by
  ext i
  simp only [purificationRowAction_apply, Matrix.mul_apply, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

/-- Partial trace pairs with a retained observable by action on the row vectors. -/
theorem trace_purificationCross_mul (u v : PurificationRows ι E) (L : Matrix ι ι ℂ) :
    (purificationCross u v * L).trace = ⟪v, purificationRowAction L u⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, purificationCross, Matrix.of_apply,
    PiLp.inner_apply, purificationRowAction_apply, inner_sum, inner_smul_right]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private theorem rowAction_adjoint (L : Matrix ι ι ℂ) (u v : PurificationRows ι E) :
    ⟪purificationRowAction Lᴴ u, v⟫_ℂ = ⟪u, purificationRowAction L v⟫_ℂ := by
  simp only [PiLp.inner_apply, purificationRowAction_apply, sum_inner, inner_smul_left,
    inner_sum, inner_smul_right, Matrix.conjTranspose_apply, starRingEnd_apply, star_star]
  rw [Finset.sum_comm]

theorem trace_purificationCross_self (u : PurificationRows ι E) :
    (purificationCross u u).trace = (‖u‖ : ℂ)^2 := by
  calc
    _ = ⟪u, u⟫_ℂ := (PiLp.inner_apply u u).symm
    _ = _ := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u

omit [Fintype ι] in
theorem purificationCross_self_posSemidef (u : PurificationRows ι E) :
    (purificationCross u u).PosSemidef :=
  Matrix.posSemidef_transpose_iff.mpr (Matrix.posSemidef_gram (𝕜 := ℂ) fun i => u i)

/-- The trace over an arbitrary environment gives a normalized finite state. -/
def purificationMarginal {n : ℕ} (u : PurificationRows (Fin n) E)
    (hu : ‖u‖ = 1) : DensityMatrix n where
  mat := purificationCross u u
  posSemidef := purificationCross_self_posSemidef u
  trace_one := by rw [trace_purificationCross_self, hu]; simp

/-- Differentiate the actual reduced matrix entries along the pure path. -/
theorem purificationMarginal_hasDerivAt {n : ℕ}
    (u : ℝ → PurificationRows (Fin n) E) (t : ℝ) (w : PurificationRows (Fin n) E)
    (hu : ∀ s, ‖u s‖ = 1) (hd : HasDerivAt u w t) (i j : Fin n) :
    HasDerivAt (fun s => (purificationMarginal (u s) (hu s)).mat i j)
      (purificationMarginalTangent (u t) w i j) t := by
  let coord (k : Fin n) : PurificationRows (Fin n) E →L[ℝ] E :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n => E) k).restrictScalars ℝ
  have hderiv (k : Fin n) : HasDerivAt (fun s => u s k) (w k) t :=
    (coord k).hasFDerivAt.comp_hasDerivAt t hd
  simpa only [purificationMarginal, purificationMarginalTangent, purificationCross,
    Matrix.add_apply, Matrix.of_apply, add_comm] using (hderiv j).inner ℂ (hderiv i)

theorem purification_norm_tangent_re_zero {n : ℕ}
    (u : ℝ → PurificationRows (Fin n) E) (t : ℝ) (w : PurificationRows (Fin n) E)
    (hu : ∀ s, ‖u s‖ = 1) (hd : HasDerivAt u w t) : (⟪u t, w⟫_ℂ).re = 0 := by
  have h := (hd.inner ℂ hd)
  have hz := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have heq : (fun s => (⟪u s, u s⟫_ℂ).re) = fun _ => (1 : ℝ) := by
    funext s
    calc
      _ = ‖u s‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (u s)).symm
      _ = 1 := by rw [hu]; norm_num
  change HasDerivAt (fun s => (⟪u s, u s⟫_ℂ).re)
    ((⟪u t, w⟫_ℂ + ⟪w, u t⟫_ℂ).re) t at hz
  rw [heq] at hz
  have hn := hz.unique (hasDerivAt_const t (1 : ℝ))
  have hr : (⟪w, u t⟫_ℂ).re = (⟪u t, w⟫_ℂ).re := by
    simpa only [Complex.conj_re] using
      (congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) w (u t))).symm
  simp only [Complex.add_re, hr] at hn
  linarith

private theorem trace_marginal_tangent_mul_re
    (u w : PurificationRows ι E) {L : Matrix ι ι ℂ} (hL : L.IsHermitian) :
    (purificationMarginalTangent u w * L).trace.re =
      2 * (⟪w, purificationRowAction L u⟫_ℂ).re := by
  simp only [purificationMarginalTangent, Matrix.add_mul, Matrix.trace_add,
    trace_purificationCross_mul]
  have h := rowAction_adjoint L u w
  rw [hL.eq] at h
  rw [← h, ← inner_conj_symm (𝕜 := ℂ) (purificationRowAction L u) w]
  simp only [Complex.add_re, Complex.conj_re]
  ring

private theorem marginal_sld_gram (u : PurificationRows ι E)
    {L : Matrix ι ι ℂ} (hL : L.IsHermitian) :
    sldInformation (purificationCross u u) L = ‖purificationRowAction L u‖^2 := by
  rw [sldInformation, trace_purificationCross_mul, rowAction_mul]
  have h := rowAction_adjoint L u (purificationRowAction L u)
  rw [hL.eq] at h
  rw [← h]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

private theorem marginal_tangent_project (u w : PurificationRows ι E)
    (hPhase : (⟪u, w⟫_ℂ).re = 0) :
    purificationMarginalTangent u (w - ⟪u, w⟫_ℂ • u) = purificationMarginalTangent u w := by
  ext i j
  simp only [purificationMarginalTangent, purificationCross, Matrix.add_apply, Matrix.of_apply,
    PiLp.sub_apply, PiLp.smul_apply, inner_sub_right, inner_sub_left, inner_smul_right,
    inner_smul_left, starRingEnd_apply]
  rw [show star ⟪u, w⟫_ℂ = -⟪u, w⟫_ℂ by
    change (starRingEnd ℂ) (⟪u, w⟫_ℂ) = -⟪u, w⟫_ℂ
    apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im, hPhase, neg_zero]]
  ring

/-- Partial trace from a normalized pure joint tangent to its finite retained
matrix cannot increase QFI, including the pure-state phase subtraction. -/
theorem purificationMarginal_sld_information_le (u w : PurificationRows ι E)
    (hu : ‖u‖ = 1) (hPhase : (⟪u, w⟫_ℂ).re = 0)
    {L : Matrix ι ι ℂ} (hL : IsSLD (purificationCross u u) (purificationMarginalTangent u w) L) :
    sldInformation (purificationCross u u) L ≤ 4 * (‖w‖^2 - ‖⟪u, w⟫_ℂ‖^2) := by
  classical
  let d := w - ⟪u, w⟫_ℂ • u
  have hh : ⟪u, d⟫_ℂ = 0 := by
    dsimp [d]
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp
  have hn : ‖w‖^2 = ‖d‖^2 + ‖⟪u, w⟫_ℂ‖^2 := by
    have heq : d + ⟪u, w⟫_ℂ • u = w := by dsimp [d]; abel
    have hor : ⟪d, ⟪u, w⟫_ℂ • u⟫_ℂ = 0 := by
      rw [inner_smul_right, ← inner_conj_symm (𝕜 := ℂ) d u, hh]
      simp
    calc
      _ = ‖d + ⟪u, w⟫_ℂ • u‖^2 := by rw [heq]
      _ = _ := by
        simpa only [← pow_two, norm_smul, hu, mul_one] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero d _ hor
  rw [← marginal_tangent_project u w hPhase] at hL
  have hgap := sld_objective_gap (X := L) hL
  have hf : sldInformation (purificationCross u u) L =
      sldObjective (purificationCross u u) (purificationMarginalTangent u d) L := by
    apply sub_eq_zero.mp
    simpa [sldInformation, d] using hgap
  rw [hf, sldObjective, trace_marginal_tangent_mul_re u d hL.1, marginal_sld_gram u hL.1, hn]
  have hpos := sq_nonneg ‖(2 : ℂ) • d - purificationRowAction L u‖
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_left, norm_smul] at hpos
  simp only [Complex.norm_ofNat, map_ofNat] at hpos
  change 0 ≤ (2 * ‖d‖)^2 - 2 * (2 * ⟪d, purificationRowAction L u⟫_ℂ).re +
    ‖purificationRowAction L u‖^2 at hpos
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hpos
  nlinarith

/-- Actual finite-output QFI from a differentiable normalized purification.
The same inequality applies to every SLD representative at singular outputs. -/
theorem purificationMarginal_path_information_le {n : ℕ}
    (u : ℝ → PurificationRows (Fin n) E) (t : ℝ) (w : PurificationRows (Fin n) E)
    (hu : ∀ s, ‖u s‖ = 1) (hd : HasDerivAt u w t) :
    let ρ := fun s => purificationMarginal (u s) (hu s)
    let A := purificationMarginalTangent (u t) w
    (∀ i j, HasDerivAt (fun s => (ρ s).mat i j) (A i j) t)
      ∧ (∃ L, IsSLD (ρ t).mat A L)
      ∧ (∀ L, IsSLD (ρ t).mat A L →
        sldInformation (ρ t).mat L ≤ 4 * (‖w‖^2 - ‖⟪u t, w⟫_ℂ‖^2)) := by
  let ρ := fun s => purificationMarginal (u s) (hu s)
  have hderiv := purificationMarginal_hasDerivAt u t w hu hd
  exact ⟨hderiv, exists_sld_of_density_derivative ρ t hderiv, fun _ hL =>
    purificationMarginal_sld_information_le (u t) w (hu t)
      (purification_norm_tangent_re_zero u t w hu hd) hL⟩

/-- The actual finite retained output of a differentiable adaptive isometric
protocol obeys the manuscript's adaptive Stinespring bound. The fixed
isometric row representation identifies the retained subsystem and environment. -/
theorem adaptiveStinespring_marginal_information_le
    {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]
    (V : ℝ → ∀ n, H n →ₗᵢ[ℂ] H (n+1)) (W : ∀ n, H n →L[ℂ] H (n+1))
    (ω : ℝ) (hV : ∀ n x, HasDerivAt (fun t => V t n x) (W n x) ω)
    (a b : ℝ) (ha : ∀ n, ‖stinespringGramDifference (V ω n) (W n)‖ ≤ a)
    (hb : ∀ n, ‖stinespringConnection (V ω n) (W n)‖ ≤ b)
    (x : H 0) (hx : ‖x‖ = 1) (m n : ℕ)
    (R : H m →ₗᵢ[ℂ] PurificationRows (Fin n) E) :
    let u := fun t => R (isometricProtocolState (V t) x m)
    let ρ := fun t => purificationMarginal (u t)
      (by rw [LinearIsometry.norm_map, norm_isometricProtocolState, hx])
    ∃ A, (∀ i j, HasDerivAt (fun t => (ρ t).mat i j) (A i j) ω) ∧
      (∃ L, IsSLD (ρ ω).mat A L) ∧
      ∀ L, IsSLD (ρ ω).mat A L → sldInformation (ρ ω).mat L ≤
        4 * (Real.sqrt (m*a) + m*b)^2 := by
  let u := fun t => R (isometricProtocolState (V t) x m)
  have hu (t : ℝ) : ‖u t‖ = 1 := by
    unfold u
    rw [LinearIsometry.norm_map, norm_isometricProtocolState, hx]
  obtain ⟨dx, hd, hnorm⟩ := adaptiveStinespring_purified_information_le V W ω hV a b ha hb x hx m
  have hd' : HasDerivAt u (R dx) ω :=
    (R.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt ω hd
  obtain ⟨hρ, hL, hle⟩ := purificationMarginal_path_information_le u ω (R dx) hu hd'
  refine ⟨_, hρ, hL, fun L hL' => (hle L hL').trans ?_⟩
  simpa only [u, LinearIsometry.norm_map, LinearIsometry.inner_map_map] using hnorm

end

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
