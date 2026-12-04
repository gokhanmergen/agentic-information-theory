import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedDickeLadder
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RaisedCosineLimit

/-! The normalized raised-cosine state in the physical logical-memory
basis. The support includes two vanishing boundary amplitudes. -/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

/-- A normalized coordinate of the raised-cosine envelope. -/
def raisedCosineMemoryAmplitude (L : ℕ) (j : Fin (2*L+1)) : ℂ :=
  (raisedCosineCoefficient L j / Real.sqrt L : ℝ)

private theorem raisedCosineCoeff_end (L : ℕ) (hL : 0 < L) : raisedCosineCoefficient L (2*L) = 0 := by
  have h : raisedCosineAngle L * ((2*L : ℕ):ℝ) = Real.pi := by
    unfold raisedCosineAngle
    push_cast
    field_simp
  rw [raisedCosineCoefficient,h,Real.sin_pi]

/-- The coefficients of the finite physically admissible state have
unit norm. -/
theorem raisedCosineMemoryAmplitude_norm (L : ℕ) (hL : 0 < L) :
    (star (raisedCosineMemoryAmplitude L) ⬝ᵥ raisedCosineMemoryAmplitude L) = 1 := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hc (j : Fin (2*L+1)) :
      star (raisedCosineMemoryAmplitude L j) * raisedCosineMemoryAmplitude L j =
        ((raisedCosineCoefficient L j)^2 / L : ℝ) := by
    unfold raisedCosineMemoryAmplitude
    simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul]
    congr 1
    rw [← pow_two,div_pow,Real.sq_sqrt hL'.le]
  simp only [dotProduct,Pi.star_apply,hc,← Complex.ofReal_sum]
  have H : ∑ j : Fin (2*L+1), raisedCosineCoefficient L j ^ 2 / (L:ℝ) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => raisedCosineCoefficient L j ^ 2 / (L:ℝ)),
      Finset.sum_range_succ,raisedCosineCoeff_end L hL]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero]
    rw [show (∑ j ∈ Finset.range (2*L), raisedCosineCoefficient L j ^ 2 / (L:ℝ)) =
      (∑ j ∈ Finset.range (2*L), raisedCosineCoefficient L j ^ 2)/L by
        simp only [div_eq_mul_inv,Finset.sum_mul], raisedCosine_sum_sq L hL,div_self hL'.ne']
  rw [H,Complex.ofReal_one]

/-- Embed the raised-cosine coefficient vector into the corresponding
Dicke shells and rotate to the physical logical-qubit basis. -/
def raisedCosineMemoryIsometryMatrix (J L : ℕ) : Matrix (LogicalBits (2*J)) (Fin (2*L+1)) ℂ :=
  logicalYAxisRotation (m := 2*J) * Matrix.of (fun (s : LogicalBits (2*J)) (j : Fin (2*L+1)) =>
    logicalDickeVector (J-L+(j:ℕ)) s)

/-- The supported Dicke shell map has orthonormal columns. This holds
for every even memory size 2J large enough to contain width L. -/
theorem raisedCosineMemoryIsometryMatrix_conjTranspose_mul (J L : ℕ) (hLJ : L ≤ J) :
    (raisedCosineMemoryIsometryMatrix J L)ᴴ * raisedCosineMemoryIsometryMatrix J L = 1 := by
  unfold raisedCosineMemoryIsometryMatrix
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc logicalYAxisRotationᴴ,
    logicalYAxisRotation_conjTranspose_mul,Matrix.one_mul]
  ext j k
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Matrix.one_apply]
  have hj : J-L+j ≤ 2*J := by omega
  have hk : J-L+k ≤ 2*J := by omega
  rw [logicalDickeVector_overlap _ _ hj hk]
  simp only [Nat.add_left_cancel_iff,Fin.ext_iff]

/-- The raised-cosine state vector in the physical logical-memory basis. -/
def raisedCosineMemoryStateVector (J L : ℕ) : LogicalBits (2*J) → ℂ :=
  (raisedCosineMemoryIsometryMatrix J L).mulVec (raisedCosineMemoryAmplitude L)

/-- The physical raised-cosine state is normalized at every allowed
finite even memory size. -/
theorem raisedCosineMemoryStateVector_norm (J L : ℕ) (hL : 0 < L) (hLJ : L ≤ J) :
    star (raisedCosineMemoryStateVector J L) ⬝ᵥ raisedCosineMemoryStateVector J L = 1 := by
  unfold raisedCosineMemoryStateVector
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    raisedCosineMemoryIsometryMatrix_conjTranspose_mul J L hLJ,Matrix.one_mulVec]
  exact raisedCosineMemoryAmplitude_norm L hL

/-- The physical memory density matrix of the raised-cosine vector. -/
def raisedCosineMemoryState (J L : ℕ) : LogicalOperator (2*J) :=
  Matrix.vecMulVec (raisedCosineMemoryStateVector J L) (star (raisedCosineMemoryStateVector J L))

/-- The finite raised-cosine memory state is positive semidefinite. -/
theorem raisedCosineMemoryState_posSemidef (J L : ℕ) : (raisedCosineMemoryState J L).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

/-- The finite raised-cosine memory state has trace one on each allowed
support. -/
theorem raisedCosineMemoryState_trace (J L : ℕ) (hL : 0 < L) (hLJ : L ≤ J) :
    (raisedCosineMemoryState J L).trace = 1 := by
  rw [raisedCosineMemoryState,Matrix.trace_vecMulVec,dotProduct_comm]
  exact raisedCosineMemoryStateVector_norm J L hL hLJ

private theorem logicalMagnetization_eq_weight {m : ℕ} (x : LogicalBits m) :
    logicalMagnetization x = 2*(logicalDickeWeight x:ℝ)-m := by
  let f (i : Fin m) : ℝ := if x i=true then 1 else 0
  have he (i : Fin m) : logicalSpinSign (x i) = 2*f i-1 := by
    cases hx : x i <;> simp [logicalSpinSign,f,hx] <;> norm_num
  have hsum : ∑ i, f i = (logicalDickeWeight x:ℝ) := by
    simp only [f,logicalDickeWeight,logicalPlusSites,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero]
  simp only [logicalMagnetization,he,Finset.sum_sub_distrib,← Finset.mul_sum,hsum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

private def raisedCosineDickeDiagonal (L : ℕ) : Matrix (Fin (2*L+1)) (Fin (2*L+1)) ℂ :=
  Matrix.diagonal (fun j => (((j:ℝ)-(L:ℝ):ℝ):ℂ))

/-- The prepared columns have exactly the specified collective Y
weights, including the two zero-amplitude edges. -/
theorem logicalJy_mul_raisedCosineMemoryIsometryMatrix (J L : ℕ) (hLJ : L ≤ J) :
    logicalJy * raisedCosineMemoryIsometryMatrix J L =
      raisedCosineMemoryIsometryMatrix J L * raisedCosineDickeDiagonal L := by
  unfold raisedCosineMemoryIsometryMatrix
  rw [← Matrix.mul_assoc,logicalJy_mul_YAxisRotation,Matrix.mul_assoc,Matrix.mul_assoc]
  congr 1
  ext x j
  simp only [raisedCosineDickeDiagonal,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.of_apply]
  by_cases hx : logicalDickeWeight x = J-L+(j:ℕ)
  · rw [logicalMagnetization_eq_weight,hx]
    push_cast [Nat.cast_sub hLJ]
    ring
  · simp [logicalDickeVector,hx]

/-- Pull a physical observable back to the finite Dicke coefficient space. -/
theorem trace_raisedCosineMemoryState_pull (J L : ℕ)
    (X : LogicalOperator (2*J)) :
    (raisedCosineMemoryState J L * X).trace =
      star (raisedCosineMemoryAmplitude L) ⬝ᵥ
        (((raisedCosineMemoryIsometryMatrix J L)ᴴ*X*raisedCosineMemoryIsometryMatrix J L).mulVec
          (raisedCosineMemoryAmplitude L)) := by
  rw [Matrix.trace_mul_comm,raisedCosineMemoryState,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,
    dotProduct_comm,raisedCosineMemoryStateVector,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]

/-- The physical collective Y first moment is the weighted Dicke
index mean of the envelope. -/
theorem raisedCosineMemoryState_Jy_moment (J L : ℕ) (hLJ : L ≤ J) :
    (raisedCosineMemoryState J L * logicalJy).trace =
      ∑ j : Fin (2*L+1), star (raisedCosineMemoryAmplitude L j) * raisedCosineMemoryAmplitude L j *
        (((j:ℝ)-(L:ℝ):ℝ):ℂ) := by
  rw [trace_raisedCosineMemoryState_pull,Matrix.mul_assoc,
    logicalJy_mul_raisedCosineMemoryIsometryMatrix J L hLJ,← Matrix.mul_assoc,
    raisedCosineMemoryIsometryMatrix_conjTranspose_mul J L hLJ,Matrix.one_mul]
  simp only [raisedCosineDickeDiagonal,Matrix.mulVec_diagonal,dotProduct,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The physical collective Y second moment equals the weighted square
of the Dicke-index displacement. -/
theorem raisedCosineMemoryState_Jy_second_moment (J L : ℕ) (hLJ : L ≤ J) :
    (raisedCosineMemoryState J L * (logicalJy*logicalJy)).trace =
      ∑ j : Fin (2*L+1), star (raisedCosineMemoryAmplitude L j) * raisedCosineMemoryAmplitude L j *
        (((j:ℝ)-(L:ℝ):ℝ):ℂ)^2 := by
  rw [trace_raisedCosineMemoryState_pull,Matrix.mul_assoc,Matrix.mul_assoc logicalJy,
    logicalJy_mul_raisedCosineMemoryIsometryMatrix J L hLJ,← Matrix.mul_assoc logicalJy,
    logicalJy_mul_raisedCosineMemoryIsometryMatrix J L hLJ]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,raisedCosineMemoryIsometryMatrix_conjTranspose_mul J L hLJ,
    Matrix.one_mul]
  simp only [raisedCosineDickeDiagonal,Matrix.diagonal_mul_diagonal',Matrix.mulVec_diagonal,dotProduct,
    Pi.star_apply,Pi.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The actual prepared second moment is the exact finite variance
coefficient of the raised-cosine calculation. -/
theorem raisedCosineMemoryState_Jy_variance_eq (J L : ℕ) (hL : 0 < L) (hLJ : L ≤ J) :
    (raisedCosineMemoryState J L * (logicalJy*logicalJy)).trace.re = raisedCosineVariance L := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  let c (j : ℕ) := ((j:ℝ)-(L:ℝ))^2 * raisedCosineCoefficient L j ^ 2
  have hterm (j : Fin (2*L+1)) :
      star (raisedCosineMemoryAmplitude L j) * raisedCosineMemoryAmplitude L j *
        (((j:ℝ)-(L:ℝ):ℝ):ℂ)^2 = ((c j / L : ℝ):ℂ) := by
    unfold raisedCosineMemoryAmplitude
    simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_pow]
    congr 1
    rw [← pow_two,div_pow,Real.sq_sqrt hL'.le]
    dsimp [c]
    ring
  rw [raisedCosineMemoryState_Jy_second_moment J L hLJ]
  simp_rw [hterm]
  rw [← Complex.ofReal_sum,Complex.ofReal_re]
  rw [Fin.sum_univ_eq_sum_range (fun j => c j / (L:ℝ)),Finset.sum_range_succ]
  have hzero : c (2*L) = 0 := by simp [c,raisedCosineCoeff_end L hL]
  rw [hzero,zero_div,add_zero]
  unfold raisedCosineVariance
  simp only [c,div_eq_mul_inv,Finset.sum_mul]

/-- The variance coefficient is strictly positive for every width in
the manuscript's squeezed bound. -/
theorem raisedCosineVariance_pos (L : ℕ) (hL : 2 ≤ L) : 0 < raisedCosineVariance L := by
  have hL' : (0:ℝ) < L := by exact_mod_cast show 0 < L by omega
  unfold raisedCosineVariance
  apply div_pos _ hL'
  apply Finset.sum_pos' (fun _ _ => by positivity)
  refine ⟨L+1,Finset.mem_range.2 (by omega),?_⟩
  have hangle : 0 < raisedCosineAngle L * (L+1:ℕ) ∧ raisedCosineAngle L * (L+1:ℕ) < Real.pi := by
    unfold raisedCosineAngle
    constructor
    · positivity
    · rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity)).2
      push_cast
      have hh : (1:ℝ) < L := by exact_mod_cast show 1 < L by omega
      nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.2 hh)]
  have hs : 0 < raisedCosineCoefficient L (L+1) :=
    Real.sin_pos_of_pos_of_lt_pi hangle.1 hangle.2
  push_cast
  simp only [add_sub_cancel_left,one_pow,one_mul]
  positivity

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
