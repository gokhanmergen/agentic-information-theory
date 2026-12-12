import InfoTheory.Core.Quantum
import InfoTheory.PaperProofs.QubitLogDetSupport.Scalar

/-!
# Entropy differences and cubic log-determinant bounds

The entropy comparison is valid for semidefinite matrices of equal trace,
including singular matrices. The Taylor estimate retains the resolvent term.
-/

open scoped BigOperators Topology Matrix ComplexOrder
open Filter Set Matrix Unitary

namespace InfoTheory.PaperProofs.QubitLogDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real logarithm of the real part of the determinant.
Every use in the logarithmic estimates has positive real determinant. -/
noncomputable def logDet (M : Matrix ι ι ℂ) : ℝ := Real.log M.det.re

/-- The positive shift used in the cutoff entropy integral. -/
noncomputable def shift (M : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  M + (t : ℂ) • 1

private theorem det_unitary_conj (U : unitary (Matrix ι ι ℂ)) (M : Matrix ι ι ℂ) :
    (conjStarAlgAut ℂ _ U M).det = M.det := by
  have h : (U : Matrix ι ι ℂ).det * ((star U : unitary _) : Matrix ι ι ℂ).det = 1 := by
    rw [← Matrix.det_mul, Unitary.coe_mul_star_self, Matrix.det_one]
  rw [conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Unitary.coe_star, h, one_mul]

private theorem trace_unitary_conj (U : unitary (Matrix ι ι ℂ)) (M : Matrix ι ι ℂ) :
    (conjStarAlgAut ℂ _ U M).trace = M.trace := by
  rw [conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

omit [Fintype ι] in
private theorem shift_diagonal (a : ι → ℝ) (t : ℝ) :
    shift (diagonal fun i => (a i : ℂ)) t = diagonal fun i => ((t + a i : ℝ) : ℂ) := by
  unfold shift
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1
  ext i
  simp [add_comm]

private theorem shift_spectral {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (t : ℝ) :
    shift M t = conjStarAlgAut ℂ _ hM.eigenvectorUnitary
      (diagonal fun i => ((t + hM.eigenvalues i : ℝ) : ℂ)) := by
  rw [← shift_diagonal]
  unfold shift
  rw [map_add, map_smul, map_one]
  exact congrArg (fun A : Matrix ι ι ℂ => A + (t : ℂ) • 1) hM.spectral_theorem

private theorem shift_det {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (t : ℝ) :
    (shift M t).det = ((∏ i, (t + hM.eigenvalues i) : ℝ) : ℂ) := by
  rw [shift_spectral hM, det_unitary_conj, Matrix.det_diagonal]
  norm_cast

private theorem shift_logDet {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {t : ℝ}
    (ht : ∀ i, 0 < t + hM.eigenvalues i) :
    logDet (shift M t) = ∑ i, Real.log (t + hM.eigenvalues i) := by
  rw [logDet, shift_det hM, Complex.ofReal_re, Real.log_prod (fun i _ => (ht i).ne')]

private theorem negPLogP_nats {a : ℝ} (ha : 0 ≤ a) :
    InfoTheory.negPLogP a * Real.log 2 = -(a * Real.log a) := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, InfoTheory.negPLogP]
  · rw [InfoTheory.negPLogP, ite_eq_right (not_le_of_gt h), InfoTheory.log2]
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

private theorem matEntropy_nats {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) :
    InfoTheory.matEntropy M * Real.log 2 =
      ∑ i, -(hM.isHermitian.eigenvalues i * Real.log (hM.isHermitian.eigenvalues i)) := by
  rw [InfoTheory.matEntropy, dite_eq_left hM.isHermitian, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => negPLogP_nats (hM.eigenvalues_nonneg i))

/-- Cutoff form of the log-determinant integral for the entropy difference of
positive semidefinite matrices of equal trace. Entropies are converted to nats. -/
theorem tendsto_logDet_entropy_difference {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : A.trace = B.trace) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, logDet (shift A t) - logDet (shift B t))
      atTop (𝓝 ((InfoTheory.matEntropy A - InfoTheory.matEntropy B) * Real.log 2)) := by
  have hsum : ∑ i, hA.isHermitian.eigenvalues i = ∑ i, hB.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, hB.isHermitian.trace_eq_sum_eigenvalues] at htr
    exact_mod_cast htr
  rw [sub_mul, matEntropy_nats hA, matEntropy_nats hB]
  apply (tendsto_integral_sum_log_sub hA.isHermitian.eigenvalues hB.isHermitian.eigenvalues
    hA.eigenvalues_nonneg hB.eigenvalues_nonneg hsum).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  apply intervalIntegral.integral_congr_Ioo_of_le hT.le
  intro t ht
  dsimp only
  rw [shift_logDet hA.isHermitian (fun i => add_pos_of_pos_of_nonneg ht.1 (hA.eigenvalues_nonneg i)),
    shift_logDet hB.isHermitian (fun i => add_pos_of_pos_of_nonneg ht.1 (hB.eigenvalues_nonneg i))]

private theorem trace_pow_eigenvalues {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (k : ℕ) :
    (X ^ k).trace.re = ∑ i, hX.eigenvalues i ^ k := by
  conv_lhs => rw [hX.spectral_theorem, ← map_pow, trace_unitary_conj, Matrix.diagonal_pow,
    Matrix.trace_diagonal]
  rw [Complex.re_sum]
  change (∑ i, ((hX.eigenvalues i : ℂ) ^ k).re) = _
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem trace_pow_mul_inv_shift_eigenvalues {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    (hpos : ∀ i, 0 < 1 + hX.eigenvalues i) (k : ℕ) :
    (X ^ k * (1 + X)⁻¹).trace.re =
      ∑ i, hX.eigenvalues i ^ k * (1 + hX.eigenvalues i)⁻¹ := by
  let U := conjStarAlgAut ℂ _ hX.eigenvectorUnitary
  let C := diagonal fun i => (((1 + hX.eigenvalues i)⁻¹ : ℝ) : ℂ)
  have hinv : (1 + X)⁻¹ = U C := by
    apply Matrix.inv_eq_right_inv
    have hshift : 1 + X = shift X 1 := by simp [shift, add_comm]
    rw [hshift, shift_spectral hX]
    change U _ * U C = _
    rw [← map_mul, ← map_one U, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    apply congrArg U
    apply congrArg Matrix.diagonal
    funext i
    change ((1 + hX.eigenvalues i : ℝ) : ℂ) * (((1 + hX.eigenvalues i)⁻¹ : ℝ) : ℂ) = 1
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hpos i).ne', Complex.ofReal_one]
  conv_lhs => rw [hinv, hX.spectral_theorem]
  change ((U _ ^ k) * U C).trace.re = _
  rw [← map_pow, ← map_mul, trace_unitary_conj, Matrix.diagonal_pow,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  rw [Complex.re_sum]
  change (∑ i, (((hX.eigenvalues i : ℂ) ^ k) * (((1 + hX.eigenvalues i)⁻¹ : ℝ) : ℂ)).re) = _
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The two-sided cubic approximation to the matrix log determinant. The
error is controlled by the fourth power and its product with the resolvent. -/
theorem logDet_cubic_trace_bounds {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    (hpos : ∀ i, 0 < 1 + hX.eigenvalues i) :
    let remainder := -logDet (1 + X) -
      (-X.trace.re + (X ^ 2).trace.re / 2 - (X ^ 3).trace.re / 3)
    0 ≤ remainder ∧
      remainder ≤ ((X ^ 4).trace.re + (X ^ 4 * (1 + X)⁻¹).trace.re) / 4 := by
  let x := hX.eigenvalues
  let r (y : ℝ) := -Real.log (1 + y) - (-y + y ^ 2 / 2 - y ^ 3 / 3)
  have hrepr : -logDet (1 + X) -
      (-X.trace.re + (X ^ 2).trace.re / 2 - (X ^ 3).trace.re / 3) = ∑ i, r (x i) := by
    rw [show 1 + X = shift X 1 by simp [shift, add_comm], shift_logDet hX hpos,
      (show X.trace.re = ∑ i, x i by simpa only [pow_one] using trace_pow_eigenvalues hX 1),
      trace_pow_eigenvalues hX 2, trace_pow_eigenvalues hX 3]
    simp only [r, x, div_eq_mul_inv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_mul]
  dsimp only
  rw [hrepr, trace_pow_eigenvalues hX 4, trace_pow_mul_inv_shift_eigenvalues hX hpos 4]
  have hr (i : ι) := log_cubic_remainder_bounds (x := x i) (by linarith [hpos i])
  refine ⟨Finset.sum_nonneg fun i _ => (hr i).1, ?_⟩
  calc
    _ ≤ ∑ i, x i ^ 4 * (1 + (1 + x i)⁻¹) / 4 :=
      Finset.sum_le_sum fun i _ => (hr i).2
    _ = _ := by
      simp only [x, mul_add, mul_one, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]

private noncomputable def inverseSqrtShiftDiagonal (d : ι → ℝ) (t : ℝ) :
    Matrix ι ι ℂ := diagonal fun i => (((Real.sqrt (t + d i))⁻¹ : ℝ) : ℂ)

/-- The relative perturbation with respect to a shifted diagonal reference. -/
noncomputable def normalizedPerturbation (d : ι → ℝ) (M : Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ :=
  let G := inverseSqrtShiftDiagonal d t
  G * (M - diagonal fun i => (d i : ℂ)) * G

omit [Fintype ι] in
private theorem inverseSqrtShiftDiagonal_posDef (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    {t : ℝ} (ht : 0 < t) : (inverseSqrtShiftDiagonal d t).PosDef :=
  PosDef.diagonal fun i => Complex.zero_lt_real.mpr
    (inv_pos.mpr (Real.sqrt_pos_of_pos (add_pos_of_pos_of_nonneg ht (hd i))))

private theorem inverseSqrtShiftDiagonal_mul (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    {t : ℝ} (ht : 0 < t) :
    inverseSqrtShiftDiagonal d t * shift (diagonal fun i => (d i : ℂ)) t *
      inverseSqrtShiftDiagonal d t = 1 := by
  rw [shift_diagonal, inverseSqrtShiftDiagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  have hr := Real.sqrt_pos_of_pos (add_pos_of_pos_of_nonneg ht (hd i))
  have hsq := Real.sq_sqrt (add_nonneg ht.le (hd i))
  have heq : (Real.sqrt (t + d i))⁻¹ * (t + d i) * (Real.sqrt (t + d i))⁻¹ = 1 := by
    field_simp [hr.ne']
    nlinarith only [hsq]
  simpa only [Pi.mul_apply, Pi.one_apply, Complex.ofReal_one, Complex.ofReal_mul] using
    congrArg Complex.ofReal heq

private theorem one_add_normalizedPerturbation (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (M : Matrix ι ι ℂ) {t : ℝ} (ht : 0 < t) :
    1 + normalizedPerturbation d M t =
      inverseSqrtShiftDiagonal d t * shift M t * inverseSqrtShiftDiagonal d t := by
  have hinv := inverseSqrtShiftDiagonal_mul d hd ht
  unfold normalizedPerturbation
  conv_lhs => rw [← hinv]
  unfold shift
  simp [mul_add, mul_sub, add_mul, sub_mul]
  abel

omit [Fintype ι] in
private theorem shift_posDef {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    {t : ℝ} (ht : 0 < t) : (shift M t).PosDef := by
  apply PosDef.posSemidef_add hM
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  exact PosDef.diagonal fun i => by simpa using Complex.zero_lt_real.mpr ht

/-- At positive shifts the relative perturbation lies in the positive
logarithm domain and has zero trace when the original diagonal agrees. -/
theorem normalizedPerturbation_properties {d : ι → ℝ} {M : Matrix ι ι ℂ}
    (hd : ∀ i, 0 ≤ d i) (hM : M.PosSemidef) (hdiag : ∀ i, M i i = (d i : ℂ))
    {t : ℝ} (ht : 0 < t) :
    (1 + normalizedPerturbation d M t).PosDef ∧ (normalizedPerturbation d M t).trace = 0 := by
  refine ⟨?_, ?_⟩
  · rw [one_add_normalizedPerturbation d hd M ht]
    have hG := inverseSqrtShiftDiagonal_posDef d hd ht
    simpa only [star_eq_conjTranspose, hG.isHermitian.eq] using
      (hG.posSemidef.posDef_iff_isUnit.mp hG).posDef_star_left_conjugate_iff.mpr
        (shift_posDef hM ht)
  · unfold normalizedPerturbation inverseSqrtShiftDiagonal Matrix.trace
    simp [Matrix.diag, Matrix.mul_diagonal, Matrix.diagonal_mul, hdiag]

/-- Positive shifts turn the normalized determinant into the ratio of the
shifted determinants of the matrix and the diagonal reference. -/
theorem neg_logDet_normalizedPerturbation {d : ι → ℝ} {M : Matrix ι ι ℂ}
    (hd : ∀ i, 0 ≤ d i) (hM : M.PosSemidef) {t : ℝ} (ht : 0 < t) :
    -logDet (1 + normalizedPerturbation d M t) =
      logDet (shift (diagonal fun i => (d i : ℂ)) t) - logDet (shift M t) := by
  let D := diagonal fun i => (d i : ℂ)
  let G := inverseSqrtShiftDiagonal d t
  let X := normalizedPerturbation d M t
  have hDX : G.det * (shift D t).det * G.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using
      congrArg Matrix.det (inverseSqrtShiftDiagonal_mul d hd ht)
  have hMX : (1 + X).det = G.det * (shift M t).det * G.det := by
    simpa only [Matrix.det_mul] using congrArg Matrix.det (one_add_normalizedPerturbation d hd M ht)
  have hprod : (shift M t).det = (shift D t).det * (1 + X).det := by
    calc
      _ = (shift M t).det * 1 := by rw [mul_one]
      _ = _ := by rw [← hDX, hMX]; ring
  have hDpos : 0 < (shift D t).det :=
    (shift_posDef (PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (hd i))) ht).det_pos
  have hMpos : 0 < (shift M t).det := (shift_posDef hM ht).det_pos
  have hDre := (Complex.pos_iff.mp hDpos).1
  have hMre := (Complex.pos_iff.mp hMpos).1
  have hprodRe : (shift M t).det.re = (shift D t).det.re * (1 + X).det.re := by
    have he := congrArg Complex.re hprod
    simpa only [Complex.mul_re, ← (Complex.pos_iff.mp hDpos).2, zero_mul, sub_zero] using he
  have hXne : (1 + X).det.re ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprodRe
    exact hMre.ne' hprodRe
  change -Real.log (1 + X).det.re = Real.log (shift D t).det.re - Real.log (shift M t).det.re
  rw [hprodRe, Real.log_mul hDre.ne' hXne]
  ring

/-- Cutoff integral of the normalized log determinant for a semidefinite
matrix and its diagonal reference. No lower bound on the diagonal is needed. -/
theorem tendsto_normalized_logDet_entropy_difference {n : ℕ}
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hd : ∀ i, 0 ≤ d i) (hM : M.PosSemidef) (hdiag : ∀ i, M i i = (d i : ℂ)) :
    let D := diagonal fun i => (d i : ℂ)
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, -logDet (1 + normalizedPerturbation d M t))
      atTop (𝓝 ((InfoTheory.matEntropy D - InfoTheory.matEntropy M) * Real.log 2)) := by
  let D := diagonal fun i => (d i : ℂ)
  have hD : D.PosSemidef := PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hd i)
  have htrace : D.trace = M.trace := by simp [D, Matrix.trace, Matrix.diag, hdiag]
  apply (tendsto_logDet_entropy_difference hD hM htrace).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  apply intervalIntegral.integral_congr_Ioo_of_le hT.le
  intro t ht
  exact (neg_logDet_normalizedPerturbation hd hM ht.1).symm

/-- The pointwise cubic expansion for a semidefinite matrix with the given
diagonal. The trace-zero perturbation removes the linear term. -/
theorem normalized_logDet_cubic_trace_bounds {d : ι → ℝ} {M : Matrix ι ι ℂ}
    (hd : ∀ i, 0 ≤ d i) (hM : M.PosSemidef) (hdiag : ∀ i, M i i = (d i : ℂ))
    {t : ℝ} (ht : 0 < t) :
    let X := normalizedPerturbation d M t
    let remainder := -logDet (1 + X) - ((X ^ 2).trace.re / 2 - (X ^ 3).trace.re / 3)
    0 ≤ remainder ∧
      remainder ≤ ((X ^ 4).trace.re + (X ^ 4 * (1 + X)⁻¹).trace.re) / 4 := by
  let X := normalizedPerturbation d M t
  obtain ⟨hpos, htr⟩ : (1 + X).PosDef ∧ X.trace = 0 :=
    normalizedPerturbation_properties hd hM hdiag ht
  have hX : X.IsHermitian := by
    simpa using hpos.isHermitian.sub (Matrix.isHermitian_one : (1 : Matrix ι ι ℂ).IsHermitian)
  have hs : (shift X 1).PosDef := by simpa [shift, add_comm] using hpos
  rw [shift_spectral hX, conjStarAlgAut_apply] at hs
  have hU : IsUnit (hX.eigenvectorUnitary : Matrix ι ι ℂ) := Unitary.isUnit_coe
  have hdiagonal := hU.posDef_star_right_conjugate_iff.mp hs
  have heig (i : ι) : 0 < 1 + hX.eigenvalues i :=
    Complex.zero_lt_real.mp (Matrix.posDef_diagonal_iff.mp hdiagonal i)
  simpa only [htr, Complex.zero_re, neg_zero, zero_add] using
    logDet_cubic_trace_bounds hX heig

end InfoTheory.PaperProofs.QubitLogDet

run_cmd do
  for result in #[``InfoTheory.PaperProofs.QubitLogDet.tendsto_logDet_entropy_difference,
      ``InfoTheory.PaperProofs.QubitLogDet.logDet_cubic_trace_bounds,
      ``InfoTheory.PaperProofs.QubitLogDet.normalizedPerturbation_properties,
      ``InfoTheory.PaperProofs.QubitLogDet.neg_logDet_normalizedPerturbation,
      ``InfoTheory.PaperProofs.QubitLogDet.tendsto_normalized_logDet_entropy_difference,
      ``InfoTheory.PaperProofs.QubitLogDet.normalized_logDet_cubic_trace_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
