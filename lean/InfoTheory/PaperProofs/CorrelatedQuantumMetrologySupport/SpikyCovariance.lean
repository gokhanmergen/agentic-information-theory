import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliGram

/-! Exact covariance and kernel geometry of the spiky-kernel family.
The paper's dimension is `n+1`. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ}

/-- The unit vector having one exceptional coordinate. -/
def spikyVector (n : ℕ) : Fin (n+1) → ℝ :=
  Fin.cases (1/Real.sqrt 2) (fun _ => 1/Real.sqrt (2*n))

/-- The unnormalized orthogonal projection in the covariance construction. -/
def spikyComplement (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  1 - Matrix.vecMulVec (spikyVector n) (spikyVector n)

/-- The diagonal congruence that normalizes the projection's diagonal. -/
def spikyNormalizingDiagonal (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.diagonal (fun i => (Real.sqrt (spikyComplement n i i))⁻¹)

/-- The Y-noise covariance of the spiky example. -/
def spikyCovariance (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  spikyNormalizingDiagonal n*spikyComplement n*spikyNormalizingDiagonal n

/-- Its distinguished kernel direction, with the physical normalization
from the diagonal congruence. -/
def spikyKernelVector (n : ℕ) : Fin (n+1) → ℝ :=
  fun i => Real.sqrt (spikyComplement n i i) * spikyVector n i

/-- The direction used in the projection has unit Euclidean norm. -/
theorem spikyVector_dot_self (hn : 0 < n) : spikyVector n ⬝ᵥ spikyVector n = 1 := by
  have hnr : (n:ℝ) ≠ 0 := by positivity
  simp only [dotProduct,Fin.sum_univ_succ,spikyVector,Fin.cases_zero,Fin.cases_succ,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,one_div,← mul_inv,Real.mul_self_sqrt (by positivity : 0 ≤ (2:ℝ)*n),
    Real.mul_self_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  field_simp
  ring

/-- All entries normalized by the diagonal congruence are positive. -/
theorem spikyComplement_diag_pos (hn : 0 < n) (i : Fin (n+1)) : 0 < spikyComplement n i i := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn.ne'
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [spikyComplement,spikyVector,Matrix.sub_apply,Matrix.one_apply_eq,Matrix.vecMulVec_apply,
      Fin.cases_zero,one_div,← mul_inv,Real.mul_self_sqrt (by norm_num : 0 ≤ (2:ℝ))]
    norm_num
  · simp only [spikyComplement,spikyVector,Matrix.sub_apply,Matrix.one_apply_eq,Matrix.vecMulVec_apply,
      Fin.cases_succ,one_div,← mul_inv,Real.mul_self_sqrt (by positivity : 0 ≤ (2:ℝ)*n)]
    have hp : 0 < (2:ℝ)*n := by positivity
    exact sub_pos.mpr ((inv_lt_one₀ hp).2 (by linarith))

private theorem spikyRankOne_mulVec (u x : Fin (n+1) → ℝ) :
    (Matrix.vecMulVec u u).mulVec x = (u ⬝ᵥ x) • u := by
  ext i
  simp [Matrix.mulVec,dotProduct,Matrix.vecMulVec_apply,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

/-- The raw complement annihilates precisely the line through the
spiky vector. -/
theorem spikyComplement_kernel_iff (hn : 0 < n) (x : Fin (n+1) → ℝ) :
    (spikyComplement n).mulVec x=0 ↔ ∃ c : ℝ, x=c • spikyVector n := by
  let u := spikyVector n
  have h : (spikyComplement n).mulVec x = x-(u ⬝ᵥ x) • u := by
    rw [spikyComplement,Matrix.sub_mulVec,Matrix.one_mulVec,spikyRankOne_mulVec]
  rw [h,sub_eq_zero]
  refine ⟨fun he => ⟨_,he⟩,?_⟩
  rintro ⟨c,rfl⟩
  rw [dotProduct_smul,spikyVector_dot_self hn,smul_eq_mul,mul_one]

/-- The normalized congruence has exactly the claimed one-dimensional
kernel. -/
theorem spikyCovariance_kernel_iff (hn : 0 < n) (x : Fin (n+1) → ℝ) :
    (spikyCovariance n).mulVec x=0 ↔ ∃ c : ℝ, x=c • spikyKernelVector n := by
  let d (i : Fin (n+1)) := Real.sqrt (spikyComplement n i i)
  let D := spikyNormalizingDiagonal n
  have hpos (i : Fin (n+1)) : 0 < d i := Real.sqrt_pos.2 (spikyComplement_diag_pos hn i)
  have hinj (y : Fin (n+1) → ℝ) : D.mulVec y = 0 ↔ y=0 := by
    constructor
    · intro h
      ext i
      have H := congrFun h i
      change (Matrix.diagonal (fun i => (d i)⁻¹)).mulVec y i = 0 at H
      simpa [Matrix.mulVec_diagonal,(hpos i).ne'] using H
    · rintro rfl; exact Matrix.mulVec_zero _
  change (D*spikyComplement n*D).mulVec x=0 ↔ _
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hinj,spikyComplement_kernel_iff hn]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    ext i
    have he := congrFun hc i
    change (Matrix.diagonal (fun j => (d j)⁻¹)).mulVec x i = c*spikyVector n i at he
    rw [Matrix.mulVec_diagonal] at he
    change x i = c*(d i*spikyVector n i)
    calc
      x i = d i*((d i)⁻¹*x i) := by rw [← mul_assoc,mul_inv_cancel₀ (hpos i).ne',one_mul]
      _ = _ := by rw [he]; ring
  · rintro ⟨c,rfl⟩
    refine ⟨c,?_⟩
    ext i
    change (Matrix.diagonal (fun j => (d j)⁻¹)).mulVec (c • spikyKernelVector n) i = c*spikyVector n i
    rw [Matrix.mulVec_diagonal]
    change (d i)⁻¹*(c*(d i*spikyVector n i)) = _
    field_simp [(hpos i).ne']

private theorem spikyComplement_hermitian (n : ℕ) : (spikyComplement n).IsHermitian := by
  ext i j
  by_cases hij : i=j
  · subst j; rfl
  · simp [spikyComplement,Matrix.conjTranspose_apply,Matrix.one_apply,Matrix.vecMulVec_apply,hij,Ne.symm hij,mul_comm]

private theorem spikyComplement_mul_self (hn : 0 < n) :
    spikyComplement n * spikyComplement n = spikyComplement n := by
  let u := spikyVector n
  let U := Matrix.vecMulVec u u
  have hU : U*U=U := by
    ext i j
    change (∑ k, (u i*u k)*(u k*u j)) = u i*u j
    calc
      _ = (u i*u j)*(∑ k, u k*u k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [show (∑ k, u k*u k)=1 from spikyVector_dot_self hn,mul_one]
  change (1-U)*(1-U)=1-U
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hU,sub_self,sub_zero,Matrix.one_mul]

/-- The raw complement is a positive semidefinite orthogonal projection. -/
theorem spikyComplement_posSemidef (hn : 0 < n) : (spikyComplement n).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (spikyComplement n)
  rwa [(spikyComplement_hermitian n).eq,spikyComplement_mul_self hn] at h

/-- Congruence preserves positive semidefiniteness and gives unit
diagonal, including the exceptional coordinate. -/
theorem spikyCovariance_posSemidef_unitDiagonal (hn : 0 < n) :
    (spikyCovariance n).PosSemidef ∧ ∀ i, spikyCovariance n i i = 1 := by
  let d (i : Fin (n+1)) := (Real.sqrt (spikyComplement n i i))⁻¹
  let D := spikyNormalizingDiagonal n
  have hD : Dᴴ=D := by
    change (Matrix.diagonal d)ᴴ=Matrix.diagonal d
    simp
  refine ⟨?_,?_⟩
  · have h := (spikyComplement_posSemidef hn).mul_mul_conjTranspose_same D
    rwa [hD] at h
  · intro i
    have h := spikyComplement_diag_pos hn i
    have hp : Real.sqrt (spikyComplement n i i) ≠ 0 := (Real.sqrt_pos.2 h).ne'
    unfold spikyCovariance spikyNormalizingDiagonal
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    field_simp
    nlinarith [Real.sq_sqrt h.le]

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
