import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliSpan
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.DephasingLongTimeGeometry
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Hadamard

/-! The exact operator distance to the Hermitian Lindblad span for a
finite spatially correlated Pauli model. -/

open ContinuousLinearMap
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ} {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]

/-- All generators of the complex Lindblad span, including their
ordered quadratic products. The Hermitian slice is imposed separately. -/
def pauliLindbladSpan (J : KX → LogicalOperator n) : Submodule ℂ (LogicalOperator n) :=
  Submodule.span ℂ ({1} ∪ Set.range J ∪ Set.range (fun p : KX × KX => J p.1 * J p.2))

/-- The combined coefficient matrix of the Z jumps and the mixed
on-site X–Y commutator columns. -/
def pauliOddColumns (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ)
    (Z : Matrix (Fin n) KZ ℝ) : Matrix (Fin n) (KZ ⊕ KX × KY) ℝ :=
  Matrix.of fun i => Sum.elim (Z i) (fun p => X i p.1 * Y i p.2)

/-- The full set of physical jumps, with separately indexed noise axes. -/
def physicalPauliJumps (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ)
    (Z : Matrix (Fin n) KZ ℝ) : KX ⊕ KY ⊕ KZ → LogicalOperator n :=
  Sum.elim (fun k => spinPauliJump .x (fun i => X i k))
    (Sum.elim (fun k => spinPauliJump .y (fun i => Y i k))
      (fun k => spinPauliJump .z (fun i => Z i k)))

private theorem complexSpinLinear_ofReal (g : Fin n → ℝ) (s : LogicalBits n) :
    complexSpinLinear (fun i => (g i : ℂ)) s = (spinLinear g s : ℂ) := by
  change (∑ i, (g i:ℂ) * logicalSpinSign (s i)) = _
  unfold spinLinear
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- The physical diagonals of a longitudinal Pauli column. -/
theorem spinPauliJump_z_eq_diagonal (g : Fin n → ℝ) :
    spinPauliJump .z g = Matrix.diagonal (fun s => (spinLinear g s : ℂ)) := by
  classical
  ext s t
  by_cases h : s=t
  · subst t
    rw [Matrix.diagonal_apply_eq,← complexSpinLinear_ofReal]
    simp [spinPauliJump,spinPauli_z,complexSpinLinear]
  · simp [spinPauliJump,spinPauli_z,Matrix.diagonal_apply_ne _ h,h]

private theorem pauliLinear_diag_isHermitian (g : Fin n → ℝ) :
    (spinPauliJump .z g).IsHermitian := by
  rw [spinPauliJump_z_eq_diagonal]
  classical
  rw [Matrix.isHermitian_diagonal_iff]
  intro s
  exact Complex.conj_ofReal _

/-- The spectral norm of the longitudinal Pauli signal is the sum of the absolute local couplings. -/
theorem pauliLinear_diag_norm (g : Fin n → ℝ) :
    ‖spinPauliJump .z g‖ = ∑ i, |g i| := by
  rw [spinPauliJump_z_eq_diagonal,Matrix.l2_opNorm_diagonal]
  change ‖fun s : LogicalBits n => (spinLinear g s : ℂ)‖ = _
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2
    intro s
    rw [Complex.norm_real,Real.norm_eq_abs]
    unfold spinLinear
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    cases s i <;> simp
  · let s : LogicalBits n := fun i => decide (0 ≤ g i)
    have h : spinLinear g s = ∑ i, |g i| := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : 0 ≤ g i <;> simp [s,hi,abs_of_nonneg,abs_of_neg,lt_of_not_ge]
    have hn := norm_le_pi_norm (fun s : LogicalBits n => (spinLinear g s : ℂ)) s
    have hnn : 0 ≤ ∑ i, |g i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    change ‖(spinLinear g s : ℂ)‖ ≤ _ at hn
    rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnn] at hn
    exact hn

private theorem pauli_entry_norm_le (O : LogicalOperator n) (s : LogicalBits n) :
    ‖O s s‖ ≤ ‖O‖ := by
  classical
  let v := EuclideanSpace.single (𝕜 := ℂ) s 1
  have hv : ‖v‖ = 1 := by simp [v,PiLp.norm_single]
  have h := PiLp.norm_apply_le (O.toEuclideanLin v) s
  have he : O.toEuclideanLin v s = O s s := by
    change (O.mulVec v.ofLp) s = _
    simp [v,PiLp.single_apply,Matrix.mulVec,dotProduct]
  have hh := (O.toEuclideanLin.toContinuousLinearMap).le_opNorm v
  simp only [hv,mul_one,LinearMap.coe_toContinuousLinearMap] at hh
  rw [Matrix.l2_opNorm_def]
  exact (le_trans (he ▸ h) hh)

private theorem oddSpinDiagonal_norm_le (O : LogicalOperator n) (s : LogicalBits n) :
    ‖oddSpinDiagonal O s‖ ≤ ‖O‖ := by
  change ‖(O s s - O (fun i => !(s i)) (fun i => !(s i)))/2‖ ≤ _
  rw [norm_div,Complex.norm_two]
  have hs := pauli_entry_norm_le O s
  have hr := pauli_entry_norm_le O (fun i => !(s i))
  have hd := norm_sub_le (O s s) (O (fun i => !(s i)) (fun i => !(s i)))
  linarith

/-- Product-law averaging of the odd diagonal gives the dual functional
of the box-constrained Lindblad-span distance. -/
def pauliBoxWitness (w : Fin n → ℝ) : LogicalOperator n →ₗ[ℂ] ℂ where
  toFun O := ∑ s : LogicalBits n, (spinProductWeight w s : ℂ) * oddSpinDiagonal O s
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]; congr 1; funext; ring

private theorem pauliBoxWitness_norm_le (w : Fin n → ℝ)
    (hw : ∀ i, |w i| ≤ 1) (O : LogicalOperator n) :
    ‖pauliBoxWitness w O‖ ≤ ‖O‖ := by
  change ‖∑ s : LogicalBits n, (spinProductWeight w s : ℂ)*oddSpinDiagonal O s‖ ≤ _
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ s : LogicalBits n, spinProductWeight w s*‖O‖ := by
      apply Finset.sum_le_sum
      intro s _
      have hp := spinProductWeight_nonneg w hw s
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (oddSpinDiagonal_norm_le O s) hp
    _ = _ := by rw [← Finset.sum_mul,sum_spinProductWeight,one_mul]

private theorem weighted_complexSpinLinear (g w : Fin n → ℝ) :
    (∑ s : LogicalBits n, (spinProductWeight w s : ℂ)*complexSpinLinear (fun i => (g i : ℂ)) s) =
      ((∑ i, g i*w i : ℝ) : ℂ) := by
  simp only [complexSpinLinear_ofReal,← Complex.ofReal_mul,← Complex.ofReal_sum,spinProductWeight_mean_signal]

private theorem pauliBoxWitness_signal (g w : Fin n → ℝ) :
    pauliBoxWitness w (spinPauliJump .z g) = ((∑ i, g i*w i : ℝ) : ℂ) := by
  change (∑ s, (spinProductWeight w s : ℂ)*oddSpinDiagonal (spinPauliJump .z g) s) = _
  rw [oddSpinDiagonal_pauliJump]
  exact weighted_complexSpinLinear g w

private theorem pauliBoxWitness_smul_linear (w g : Fin n → ℝ) (c : ℂ) :
    (∑ s : LogicalBits n, (spinProductWeight w s : ℂ) *
      (c • complexSpinLinear (fun i => (g i : ℂ))) s) =
      c * ((∑ i, g i*w i : ℝ) : ℂ) := by
  rw [← weighted_complexSpinLinear g w,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

private theorem pauliWitness_jump_zero (X : Matrix (Fin n) KX ℝ)
    (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (w : Fin n → ℝ) (hW : dephasingFactor (pauliOddColumns X Y Z) w = 0)
    (k : KX ⊕ KY ⊕ KZ) :
    pauliBoxWitness w (physicalPauliJumps X Y Z k) = 0 := by
  have hz (k : KZ) : ∑ i, Z i k*w i = 0 := by
    have H := congrArg (fun v : EuclideanSpace ℝ (KZ ⊕ KX × KY) => v (Sum.inl k)) hW
    simpa [dephasingFactor_apply,pauliOddColumns] using H
  rcases k with k | (k | k)
  · simp [physicalPauliJumps,pauliBoxWitness,oddSpinDiagonal_pauliJump]
  · simp [physicalPauliJumps,pauliBoxWitness,oddSpinDiagonal_pauliJump]
  · simpa [physicalPauliJumps,pauliBoxWitness_signal,hz k]

/-- Only the mixed transverse overlaps are needed for the product-law
witness to vanish on all ordered products of two jumps. -/
theorem pauliWitness_jump_mul_zero_of_mixed (X : Matrix (Fin n) KX ℝ)
    (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (w : Fin n → ℝ) (hxy : ∀ (k : KX) (l : KY), ∑ i, X i k*Y i l*w i = 0)
    (k l : KX ⊕ KY ⊕ KZ) :
    pauliBoxWitness w (physicalPauliJumps X Y Z k * physicalPauliJumps X Y Z l) = 0 := by
  rcases k with k | (k | k) <;> rcases l with l | (l | l) <;>
    simp [physicalPauliJumps,pauliBoxWitness,oddSpinDiagonal_pauliJump_mul]
  · change (∑ s, (spinProductWeight w s : ℂ) *
      (Complex.I • complexSpinLinear (fun i => ((X i k*Y i l:ℝ):ℂ))) s) = 0
    rw [pauliBoxWitness_smul_linear,hxy k l,Complex.ofReal_zero,mul_zero]
  · have H : (∑ i, Y i k*X i l*w i) = 0 := by simpa only [mul_comm (X _ _)] using hxy l k
    change (∑ s, (spinProductWeight w s : ℂ) *
      (Complex.I • complexSpinLinear (fun i => ((Y i k*X i l:ℝ):ℂ))) s) = 0
    rw [pauliBoxWitness_smul_linear,H,Complex.ofReal_zero,mul_zero]

private theorem pauliWitness_annihilates_span (X : Matrix (Fin n) KX ℝ)
    (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (w : Fin n → ℝ) (hW : dephasingFactor (pauliOddColumns X Y Z) w = 0)
    {S : LogicalOperator n} (hS : S ∈ pauliLindbladSpan (physicalPauliJumps X Y Z)) :
    pauliBoxWitness w S = 0 := by
  have hle : pauliLindbladSpan (physicalPauliJumps X Y Z) ≤ (pauliBoxWitness w).ker := by
    apply Submodule.span_le.2
    rintro O (h | ⟨⟨k,l⟩,rfl⟩)
    · rcases h with h | ⟨k,rfl⟩
      · rcases Set.mem_singleton_iff.mp h with rfl
        simp [pauliBoxWitness]
      · exact pauliWitness_jump_zero X Y Z w hW k
    · apply pauliWitness_jump_mul_zero_of_mixed X Y Z w _ k l
      intro p q
      have H := congrArg (fun v : EuclideanSpace ℝ (KZ ⊕ KX × KY) => v (Sum.inr (p,q))) hW
      simpa [dephasingFactor_apply,pauliOddColumns] using H
  exact hle hS

private theorem pauli_odd_column_mem_span (X : Matrix (Fin n) KX ℝ)
    (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ) (k : KZ ⊕ KX × KY) :
    spinPauliJump .z (fun i => pauliOddColumns X Y Z i k) ∈
      pauliLindbladSpan (physicalPauliJumps X Y Z) := by
  let J := physicalPauliJumps X Y Z
  let U := pauliLindbladSpan J
  change _ ∈ U
  have hjump (k : KX ⊕ KY ⊕ KZ) : J k ∈ U :=
    Submodule.subset_span (Or.inl (Or.inr ⟨k,rfl⟩))
  have hprod (k l : KX ⊕ KY ⊕ KZ) : J k * J l ∈ U :=
    Submodule.subset_span (Or.inr ⟨(k,l),rfl⟩)
  rcases k with k | ⟨k,l⟩
  · exact hjump (Sum.inr (Sum.inr k))
  · have h := U.sub_mem (hprod (Sum.inl k) (Sum.inr (Sum.inl l)))
      (hprod (Sum.inr (Sum.inl l)) (Sum.inl k))
    change spinPauliJump .x (fun i => X i k) * spinPauliJump .y (fun i => Y i l) -
      spinPauliJump .y (fun i => Y i l) * spinPauliJump .x (fun i => X i k) ∈ U at h
    rw [spinPauliJump_xy_commutator] at h
    have hc : (2*Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have H := U.smul_mem ((2*Complex.I)⁻¹) h
    rw [smul_smul,inv_mul_cancel₀ hc,one_smul] at H
    exact H

private def longitudinalPauli : (Fin n → ℝ) →ₗ[ℝ] LogicalOperator n where
  toFun := spinPauliJump .z
  map_add' g f := by
    ext s t
    simp [spinPauliJump,Matrix.sum_apply,Matrix.smul_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c g := by
    ext s t
    simp [spinPauliJump,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.real_smul,Finset.mul_sum,mul_assoc]

private theorem pauli_z_column_combination (X : Matrix (Fin n) KX ℝ)
    (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ) (α : KZ ⊕ KX × KY → ℝ) :
    spinPauliJump .z ((pauliOddColumns X Y Z).mulVec α) ∈ pauliLindbladSpan (physicalPauliJumps X Y Z) := by
  let W := pauliOddColumns X Y Z
  have h (i : Fin n) : W.mulVec α i = (∑ k, α k • (fun i => W i k)) i := by
    simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  change longitudinalPauli (W.mulVec α) ∈ _
  rw [funext h,map_sum]
  apply Submodule.sum_mem
  intro k _
  rw [map_smul]
  have H := (pauliLindbladSpan (physicalPauliJumps X Y Z)).smul_mem (α k : ℂ)
    (pauli_odd_column_mem_span X Y Z k)
  exact H

/-- The exact attained operator-norm distance from the signal to the
Hermitian Lindblad span. The box uses the common annihilator of the
physical Z columns and the pairwise products of physical X and Y columns. -/
theorem pauliLindbladDistance_isLeast (X : Matrix (Fin n) KX ℝ)
    (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ) (g : Fin n → ℝ) :
    IsLeast {r : ℝ | ∃ S : LogicalOperator n, S ∈ pauliLindbladSpan (physicalPauliJumps X Y Z) ∧
      S.IsHermitian ∧ r = ‖spinPauliJump .z g - S‖}
      (sSup {r : ℝ | ∃ w : Fin n → ℝ, ‖w‖ ≤ 1 ∧ dephasingFactor (pauliOddColumns X Y Z) w = 0 ∧
        r = spinDotFunctional g w}) := by
  let W := pauliOddColumns X Y Z
  obtain ⟨w,α,hw,hW,ha,hmax⟩ := dephasingNullBoxGauge 1 zero_lt_one W g
  simp only [Real.sqrt_one,one_mul] at ha
  have hsSup : (sSup {r : ℝ | ∃ w : Fin n → ℝ, ‖w‖ ≤ 1 ∧ dephasingFactor W w = 0 ∧
      r = spinDotFunctional g w}) = spinDotFunctional g w := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨w,hw,hW,rfl⟩, by rintro _ ⟨z,hz,hzW,rfl⟩; exact hmax z hz hzW⟩
  change IsLeast _ (sSup {r : ℝ | ∃ w : Fin n → ℝ, ‖w‖ ≤ 1 ∧ dephasingFactor W w = 0 ∧
      r = spinDotFunctional g w})
  rw [hsSup]
  constructor
  · refine ⟨spinPauliJump .z (W.mulVec α),pauli_z_column_combination X Y Z α,
      pauliLinear_diag_isHermitian _,?_⟩
    change spinDotFunctional g w = ‖longitudinalPauli g - longitudinalPauli (W.mulVec α)‖
    rw [← map_sub]
    change spinDotFunctional g w = ‖spinPauliJump .z (g-W.mulVec α)‖
    rw [pauliLinear_diag_norm]
    exact ha.symm
  · rintro _ ⟨S,hS,_,rfl⟩
    have h := pauliBoxWitness_norm_le w (fun i => by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm w i).trans hw) (spinPauliJump .z g - S)
    rw [map_sub,pauliWitness_annihilates_span X Y Z w hW hS,sub_zero,pauliBoxWitness_signal,
      Complex.norm_real,Real.norm_eq_abs] at h
    rw [spinDotFunctional_apply]
    exact (le_abs_self _).trans h


end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
