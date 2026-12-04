import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.ProductPurificationCompression

/-! The off-code Pauli leakages form a common Gram matrix on the two
logical symbols; this is the input to explicit syndrome recovery. -/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The part of a jump applied to a codeword that lies outside the
encoded logical space. -/
def codeLeakage (V : Matrix S Bool ℂ) (L : Matrix S S ℂ) : Matrix S Bool ℂ :=
  (1-V*Vᴴ)*(L*V)

/-- The leakage Gram subtracts the product of the two compressed
jumps from the compressed product. -/
theorem codeLeakage_gram (V : Matrix S Bool ℂ) (hv : Vᴴ*V = 1) (A B : Matrix S S ℂ) :
    (codeLeakage V A)ᴴ * codeLeakage V B =
      Vᴴ*(Aᴴ*B)*V-(Vᴴ*Aᴴ*V)*(Vᴴ*B*V) := by
  let P := V*Vᴴ
  let Q : Matrix S S ℂ := 1-P
  have hPP : P*P = P := by
    calc
      P*P = V*((Vᴴ*V)*Vᴴ) := by simp only [P,Matrix.mul_assoc]
      _ = P := by rw [hv,Matrix.one_mul]
  have hQ : Qᴴ = Q := by simp [Q,P,Matrix.conjTranspose_mul]
  have hQQ : Q*Q = Q := by simp [Q,Matrix.sub_mul,Matrix.mul_sub,hPP]
  calc
    _ = Vᴴ*(Aᴴ*((Qᴴ*Q)*(B*V))) := by
      simp only [codeLeakage,Q,P,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [hQ,hQQ]
      simp only [Q,P,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_assoc]

private theorem purificationLogicalZ_mul_self :
    purificationLogicalZ * purificationLogicalZ = 1 := by
  rw [purificationLogicalZ,Matrix.diagonal_mul_diagonal']
  ext b c
  cases b <;> cases c <;> norm_num [Matrix.diagonal_apply,Pi.mul_apply,Matrix.one_apply]

variable {n : ℕ} {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]

/-- The compression coefficient is zero for a transverse jump and
the physical longitudinal column's dot product otherwise. -/
def pauliLogicalCoefficient (Z : Matrix (Fin n) KZ ℝ) (w : Fin n → ℝ) :
    KX ⊕ KY ⊕ KZ → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun k => ∑ i, Z i k*w i))

/-- The logical compression of any physical jump is its longitudinal
coefficient times the logical Z matrix. -/
theorem productPurificationCode_pauli_compression
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1) (k : KX ⊕ KY ⊕ KZ) :
    (productPurificationCode w)ᴴ * appendPurifyingIdentity w (physicalPauliJumps X Y Z k) *
      productPurificationCode w =
      (pauliLogicalCoefficient Z w k : ℂ) • purificationLogicalZ := by
  rcases k with k|(k|k)
  · simpa [physicalPauliJumps,pauliLogicalCoefficient] using
      productPurificationCode_transverse_compression w (fun i => X i k) hw .x (by decide)
  · simpa [physicalPauliJumps,pauliLogicalCoefficient] using
      productPurificationCode_transverse_compression w (fun i => Y i k) hw .y (by decide)
  · exact productPurificationCode_longitudinal_compression w (fun i => Z i k) hw

/-- For the explicit product-purification code the off-code leakage
Gram is scalar on the entire logical code, including its coherence. -/
theorem productPurificationCode_leakage_gram
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (hxy : ∀ (k : KX) (l : KY), ∑ i, X i k*Y i l*w i=0)
    (k l : KX ⊕ KY ⊕ KZ) :
    let J := physicalPauliJumps X Y Z
    let A := appendPurifyingIdentity w
    let V := productPurificationCode w
    (codeLeakage V (A (J k)))ᴴ * codeLeakage V (A (J l)) =
      (boxProbeExpectation w (J k*J l) -
        (pauliLogicalCoefficient Z w k:ℂ)*(pauliLogicalCoefficient Z w l:ℂ)) • 1 := by
  dsimp only
  rw [codeLeakage_gram _ (productPurificationCode_isometry w hw),
    productPurificationCode_pauli_adjoint_pair_compression X Y Z w hw hxy]
  have h (k : KX ⊕ KY ⊕ KZ) :
      (appendPurifyingIdentity w (physicalPauliJumps X Y Z k))ᴴ =
        appendPurifyingIdentity w (physicalPauliJumps X Y Z k) := by
    rw [appendPurifyingIdentity_conjTranspose]
    congr 1
    rcases k with k|(k|k) <;> exact (spinPauliJump_isHermitian _ _).eq
  rw [h k, productPurificationCode_pauli_compression X Y Z w hw,
    productPurificationCode_pauli_compression X Y Z w hw,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,purificationLogicalZ_mul_self,← sub_smul]

/-- The scalar leakage form is positive semidefinite, since it is the
Gram matrix of the off-code vectors for either logical basis state. -/
theorem productPurificationCode_leakage_gram_posSemidef
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (hxy : ∀ (k : KX) (l : KY), ∑ i, X i k*Y i l*w i=0) :
    let J := physicalPauliJumps X Y Z
    (Matrix.of fun (k l : KX ⊕ KY ⊕ KZ) => boxProbeExpectation w (J k*J l) -
        (pauliLogicalCoefficient Z w k:ℂ)*(pauliLogicalCoefficient Z w l:ℂ)).PosSemidef := by
  classical
  dsimp only
  let E k := codeLeakage (productPurificationCode w) (appendPurifyingIdentity w (physicalPauliJumps X Y Z k))
  let U : Matrix (TaggedPurifiedProbe w) (KX ⊕ KY ⊕ KZ) ℂ := Matrix.of fun p k => E k p false
  have h (k l : KX ⊕ KY ⊕ KZ) : (Uᴴ*U) k l = ((E k)ᴴ*E l) false false := rfl
  have he : (Matrix.of fun (k l : KX ⊕ KY ⊕ KZ) =>
      boxProbeExpectation w (physicalPauliJumps X Y Z k*physicalPauliJumps X Y Z l) -
        (pauliLogicalCoefficient Z w k:ℂ)*(pauliLogicalCoefficient Z w l:ℂ)) = Uᴴ*U := by
    ext k l
    rw [h,show (E k)ᴴ*E l = _ from productPurificationCode_leakage_gram X Y Z w hw hxy k l]
    simp [Matrix.one_apply]
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self U

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
