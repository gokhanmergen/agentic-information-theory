import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The two-site difference block and all-ones tail covariance from
Proposition 1, with matrix inverse on its actual physical space. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {m : ℕ}

/-- The first two probe sites and the remaining `m` sites. -/
abbrev LocalizedBits (m : ℕ) := Fin 2 ⊕ Fin m

/-- The normalized difference direction supported on the first pair. -/
def localizedDifference (m : ℕ) : LocalizedBits m → ℝ := Sum.elim (fun i => if i=0 then 1 else -1) (fun _ => 0)

/-- The collective direction supported on the tail block. -/
def localizedTail (m : ℕ) : LocalizedBits m → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)

private def localizedHead (m : ℕ) : LocalizedBits m → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

/-- The exact block covariance, with the antiferromagnetic leading
pair and the all-ones collective tail. -/
def localizedBlockCovariance (m : ℕ) : Matrix (LocalizedBits m) (LocalizedBits m) ℝ :=
  Matrix.vecMulVec (localizedDifference m) (localizedDifference m) +
    Matrix.vecMulVec (localizedTail m) (localizedTail m)

/-- The physical block covariance is positive semidefinite. -/
theorem localizedBlockCovariance_posSemidef (m : ℕ) : (localizedBlockCovariance m).PosSemidef := by
  unfold localizedBlockCovariance
  apply Matrix.PosSemidef.add
  · simpa using Matrix.posSemidef_vecMulVec_self_star (localizedDifference m)
  · simpa using Matrix.posSemidef_vecMulVec_self_star (localizedTail m)

private theorem realRankOne_action {S : Type*} [Fintype S] (u x : S → ℝ) :
    (Matrix.vecMulVec u u).mulVec x = (u ⬝ᵥ x) • u := by
  ext i
  simp [Matrix.mulVec,dotProduct,Matrix.vecMulVec_apply,Finset.mul_sum,mul_left_comm,mul_comm]

/-- The exact physical signal and noise forms of the localized covariance. -/
theorem localizedBlockCovariance_forms (w : LocalizedBits m → ℝ) :
    (1 : LocalizedBits m → ℝ) ⬝ᵥ w = w (Sum.inl 0)+w (Sum.inl 1)+(∑ i, w (Sum.inr i)) ∧
    w ⬝ᵥ (localizedBlockCovariance m).mulVec w =
      (w (Sum.inl 0)-w (Sum.inl 1))^2+(∑ i, w (Sum.inr i))^2 := by
  constructor
  · simp [dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two]
  · rw [localizedBlockCovariance, Matrix.add_mulVec, realRankOne_action, realRankOne_action,
      dotProduct_add,dotProduct_smul,dotProduct_smul]
    simp only [smul_eq_mul,pow_two]
    have hv : localizedDifference m ⬝ᵥ w = w (Sum.inl 0)-w (Sum.inl 1) := by
      simp [localizedDifference,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,sub_eq_add_neg]
    have hu : localizedTail m ⬝ᵥ w = ∑ i, w (Sum.inr i) := by
      simp [localizedTail,dotProduct,Fintype.sum_sum_type]
    simp only [dotProduct_comm w (localizedDifference m),dotProduct_comm w (localizedTail m),hv,hu]

private theorem localizedBlockCovariance_head (m : ℕ) : (localizedBlockCovariance m).mulVec (localizedHead m)=0 := by
  rw [localizedBlockCovariance,Matrix.add_mulVec,realRankOne_action,realRankOne_action]
  have hv : localizedDifference m ⬝ᵥ localizedHead m=0 := by
    norm_num [localizedDifference,localizedHead,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two]
  have hu : localizedTail m ⬝ᵥ localizedHead m=0 := by
    simp [localizedTail,localizedHead,dotProduct,Fintype.sum_sum_type]
  simp [hv,hu]

private theorem localizedBlockCovariance_tail (m : ℕ) :
    (localizedBlockCovariance m).mulVec (localizedTail m) = (m:ℝ) • localizedTail m := by
  rw [localizedBlockCovariance,Matrix.add_mulVec,realRankOne_action,realRankOne_action]
  have hv : localizedDifference m ⬝ᵥ localizedTail m=0 := by
    simp [localizedDifference,localizedTail,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two]
  have hu : localizedTail m ⬝ᵥ localizedTail m=(m:ℝ) := by
    simp [localizedTail,dotProduct,Fintype.sum_sum_type]
  simp [hv,hu]

/-- The paper's inverse spectral surrogate has the displayed lower
bound. The proof computes the stronger exact inverse quadratic form
on the pair and collective directions. -/
theorem localizedBlockCovariance_inverse_form (m : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    let Q := b • localizedBlockCovariance m+a • (1 : Matrix (LocalizedBits m) (LocalizedBits m) ℝ)
    (1 : LocalizedBits m → ℝ) ⬝ᵥ Q⁻¹.mulVec 1 = 2/a+(m:ℝ)/(b*m+a) := by
  dsimp only
  let Q := b • localizedBlockCovariance m+a • (1 : Matrix (LocalizedBits m) (LocalizedBits m) ℝ)
  let x := a⁻¹ • localizedHead m + (b*m+a)⁻¹ • localizedTail m
  have hab : 0 < b*(m:ℝ)+a := by positivity
  have hSemi := (localizedBlockCovariance_posSemidef m).smul hb
  have hPos := (Matrix.PosDef.one : (1 : Matrix (LocalizedBits m) (LocalizedBits m) ℝ).PosDef).smul ha
  have hQp : Q.PosDef := by
    simpa [Q,add_comm] using hPos.add_posSemidef hSemi
  have hQ (v : LocalizedBits m → ℝ) : Q.mulVec v = b • (localizedBlockCovariance m).mulVec v + a • v := by
    simp [Q,Matrix.add_mulVec,Matrix.smul_mulVec]
  have hh : localizedHead m+localizedTail m=(1 : LocalizedBits m → ℝ) := by
    ext i; cases i <;> simp [localizedHead,localizedTail]
  have hx : Q.mulVec x = 1 := by
    change Q.mulVec (a⁻¹ • localizedHead m + (b*m+a)⁻¹ • localizedTail m) = 1
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hQ,hQ,
      localizedBlockCovariance_head,localizedBlockCovariance_tail]
    simp only [smul_zero,zero_add,smul_smul,← add_smul,inv_mul_cancel₀ ha.ne',inv_mul_cancel₀ hab.ne',one_smul]
    exact hh
  have hDet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQp.isUnit
  have hSol : Q⁻¹.mulVec 1=x := by
    rw [← hx,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul Q hDet,Matrix.one_mulVec]
  change (1 : LocalizedBits m → ℝ) ⬝ᵥ Q⁻¹.mulVec 1 = _
  rw [hSol]
  have hsumH : (1 : LocalizedBits m → ℝ) ⬝ᵥ localizedHead m=2 := by
    norm_num [localizedHead,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two]
  have hsumT : (1 : LocalizedBits m → ℝ) ⬝ᵥ localizedTail m=m := by
    simp [localizedTail,dotProduct,Fintype.sum_sum_type]
  simp only [x,dotProduct_add,dotProduct_smul,hsumH,hsumT,smul_eq_mul,div_eq_mul_inv]
  ring

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
