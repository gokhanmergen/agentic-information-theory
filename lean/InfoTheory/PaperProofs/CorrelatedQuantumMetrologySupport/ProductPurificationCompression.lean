import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliDistance
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.ProductPurification

/-! Compression by the physical product purification and tag. The
tag guarantees zero off-diagonal matrix elements of every probe-only
operator, including noncommuting Pauli products. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ}

abbrev TaggedPurifiedProbe (w : Fin n → ℝ) := LogicalBits n × (PurificationBits w × Bool)

private def logicalPurificationBranch (w : Fin n → ℝ) (b : Bool) :
    LogicalBits n → PurificationBits w → ℂ :=
  if b then reflectedBoxPurification w else boxPurification w

/-- The two columns of the code are the reflected product
purifications with distinct ancillary tags. -/
def productPurificationCode (w : Fin n → ℝ) : Matrix (TaggedPurifiedProbe w) Bool ℂ :=
  Matrix.of fun p b => if p.2.2=b then logicalPurificationBranch w b p.1 p.2.1 else 0

/-- The probe operator tensored with the identity on all retained
fractional-site qubits and the tag. -/
def appendPurifyingIdentity (w : Fin n → ℝ) (O : LogicalOperator n) :
    Matrix (TaggedPurifiedProbe w) (TaggedPurifiedProbe w) ℂ :=
  open Classical in
  Matrix.of fun p q => if p.2=q.2 then O p.1 q.1 else 0

private theorem appendPurifyingIdentity_mul_code (w : Fin n → ℝ) (O : LogicalOperator n)
    (p : TaggedPurifiedProbe w) (b : Bool) :
    (appendPurifyingIdentity w O * productPurificationCode w) p b =
      if p.2.2=b then ∑ t, O p.1 t * logicalPurificationBranch w b t p.2.1 else 0 := by
  classical
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have h (t : LogicalBits n) : (∑ a : PurificationBits w × Bool,
      appendPurifyingIdentity w O p (t,a) * productPurificationCode w (t,a) b) =
      if p.2.2=b then O p.1 t * logicalPurificationBranch w b t p.2.1 else 0 := by
    rw [Finset.sum_eq_single p.2]
    · by_cases he : p.2.2=b <;> simp [appendPurifyingIdentity,productPurificationCode,he]
    · intro a _ ha
      simp [appendPurifyingIdentity,Ne.symm ha]
    · simp
  simp_rw [h]
  by_cases htag : p.2.2=b <;> simp [htag]

private theorem logicalPurificationBranch_partialTrace (w : Fin n → ℝ)
    (hw : ∀ i, |w i| ≤ 1) (b : Bool) (s t : LogicalBits n) :
    (∑ a : PurificationBits w, logicalPurificationBranch w b s a *
      star (logicalPurificationBranch w b t a)) =
      if s=t then (spinProductWeight (if b then -w else w) s:ℂ) else 0 := by
  cases b
  · simpa [logicalPurificationBranch] using boxPurification_partialTrace w hw s t
  · simpa [logicalPurificationBranch] using reflectedBoxPurification_partialTrace w hw s t

private theorem compression_sum_tag (w : Fin n → ℝ) (O : LogicalOperator n)
    (b c : Bool) (s : LogicalBits n) (a : PurificationBits w) :
    (∑ q : Bool, star (productPurificationCode w (s,a,q) b) *
      (appendPurifyingIdentity w O * productPurificationCode w) (s,a,q) c) =
      if b=c then
        star (logicalPurificationBranch w b s a) * (∑ t, O s t * logicalPurificationBranch w b t a)
      else 0 := by
  rw [Finset.sum_eq_single b]
  · by_cases h : b=c
    · subst c
      rw [appendPurifyingIdentity_mul_code]
      simp [productPurificationCode]
    · rw [appendPurifyingIdentity_mul_code]
      simp [productPurificationCode,h]
  · intro q _ hq
    simp [productPurificationCode,hq]
  · simp

/-- Compression of any probe operator has exactly the two product-law
expectations on the diagonal and vanishes between the tagged branches. -/
theorem productPurificationCode_compression (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (O : LogicalOperator n) (b c : Bool) :
    ((productPurificationCode w)ᴴ * appendPurifyingIdentity w O * productPurificationCode w) b c =
      if b=c then ∑ s : LogicalBits n, (spinProductWeight (if b then -w else w) s:ℂ) * O s s else 0 := by
  classical
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,Fintype.sum_prod_type,compression_sum_tag]
  by_cases hbc : b=c
  · simp only [if_pos hbc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    have he (t : LogicalBits n) :
        (∑ a : PurificationBits w, star (logicalPurificationBranch w b s a) *
          (O s t * logicalPurificationBranch w b t a)) =
          O s t * (∑ a : PurificationBits w, logicalPurificationBranch w b t a *
            star (logicalPurificationBranch w b s a)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    simp only [he,logicalPurificationBranch_partialTrace w hw]
    rw [Finset.sum_eq_single s]
    · simp [mul_comm]
    · intro t _ ht; simp [ht]
    · simp
  · simp [hbc]

private theorem appendPurifyingIdentity_one (w : Fin n → ℝ) :
    appendPurifyingIdentity w 1 = 1 := by
  classical
  ext p q
  rcases p with ⟨s,a,b⟩
  rcases q with ⟨t,d,c⟩
  simp only [appendPurifyingIdentity,Matrix.of_apply,Matrix.one_apply,Prod.mk.injEq]
  aesop

/-- The two physically prepared and tagged product vectors are
orthonormal for every point of the box. -/
theorem productPurificationCode_isometry (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    (productPurificationCode w)ᴴ * productPurificationCode w = 1 := by
  ext b c
  have H := productPurificationCode_compression w hw 1 b c
  rw [appendPurifyingIdentity_one,Matrix.mul_one] at H
  simpa [Matrix.one_apply,← Complex.ofReal_sum,sum_spinProductWeight] using H

/-- The product-law expectation of a probe operator. -/
def boxProbeExpectation (w : Fin n → ℝ) (O : LogicalOperator n) : ℂ :=
  ∑ s, (spinProductWeight w s : ℂ) * O s s

/-- Reflection of the code swaps the two product laws, so the odd
diagonal witnesses exactly half the difference of expectations. -/
theorem pauliBoxWitness_eq_expectation_diff (w : Fin n → ℝ) (O : LogicalOperator n) :
    pauliBoxWitness w O = (boxProbeExpectation w O - boxProbeExpectation (-w) O)/2 := by
  let flip : LogicalBits n ≃ LogicalBits n :=
    { toFun := fun s i => !(s i)
      invFun := fun s i => !(s i)
      left_inv := fun s => funext fun i => Bool.not_not (s i)
      right_inv := fun s => funext fun i => Bool.not_not (s i) }
  have he : boxProbeExpectation (-w) O =
      ∑ s, (spinProductWeight w s : ℂ) * O (fun i => !(s i)) (fun i => !(s i)) := by
    unfold boxProbeExpectation
    rw [← flip.sum_comp (fun s => (spinProductWeight (-w) s : ℂ)*O s s)]
    apply Finset.sum_congr rfl
    intro s _
    have hf : flip s = fun i => !(s i) := rfl
    simp [hf,spinProductWeight_neg]
  rw [he]
  change (∑ s, (spinProductWeight w s : ℂ)*((O s s - O (fun i => !(s i)) (fun i => !(s i)))/2)) = _
  unfold boxProbeExpectation
  rw [← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- A physical probe operator with equal reflected product-law means
compresses to a scalar on the tagged code. -/
theorem productPurificationCode_compression_scalar (w : Fin n → ℝ)
    (hw : ∀ i, |w i| ≤ 1) (O : LogicalOperator n) (hO : pauliBoxWitness w O = 0) :
    (productPurificationCode w)ᴴ * appendPurifyingIdentity w O * productPurificationCode w =
      boxProbeExpectation w O • 1 := by
  have hE : boxProbeExpectation w O = boxProbeExpectation (-w) O := by
    rw [pauliBoxWitness_eq_expectation_diff] at hO
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hO).resolve_right (by norm_num))
  ext b c
  rw [productPurificationCode_compression w hw]
  cases b <;> cases c <;> simp [Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
  · rfl
  · exact hE.symm

/-- All ordered pairs of physical Pauli jump operators have scalar
compression under the sole transverse overlap condition. -/
theorem productPurificationCode_pauli_pair_compression
    {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (hxy : ∀ (k : KX) (l : KY), ∑ i, X i k * Y i l * w i = 0)
    (k l : KX ⊕ KY ⊕ KZ) :
    let O := physicalPauliJumps X Y Z k * physicalPauliJumps X Y Z l
    (productPurificationCode w)ᴴ * appendPurifyingIdentity w O * productPurificationCode w =
      boxProbeExpectation w O • 1 :=
  productPurificationCode_compression_scalar w hw _ (pauliWitness_jump_mul_zero_of_mixed X Y Z w hxy k l)


/-- The logical Z matrix for the ordered tags false and true. -/
def purificationLogicalZ : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then -1 else 1

/-- The tensor identity embedding preserves multiplication exactly. -/
theorem appendPurifyingIdentity_mul (w : Fin n → ℝ) (O B : LogicalOperator n) :
    appendPurifyingIdentity w (O*B) = appendPurifyingIdentity w O * appendPurifyingIdentity w B := by
  classical
  ext p q
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have H (s : LogicalBits n) :
      (∑ a : PurificationBits w × Bool,
        appendPurifyingIdentity w O p (s,a) * appendPurifyingIdentity w B (s,a) q) =
      if p.2=q.2 then O p.1 s * B s q.1 else 0 := by
    rw [Finset.sum_eq_single p.2]
    · by_cases hpq : p.2=q.2 <;> simp [appendPurifyingIdentity,hpq]
    · intro a _ ha
      simp [appendPurifyingIdentity,Ne.symm ha]
    · simp
  simp_rw [H]
  by_cases hpq : p.2=q.2 <;> simp [appendPurifyingIdentity,hpq,Matrix.mul_apply]

/-- Appending an identity preserves the adjoint. -/
theorem appendPurifyingIdentity_conjTranspose (w : Fin n → ℝ) (O : LogicalOperator n) :
    (appendPurifyingIdentity w O)ᴴ = appendPurifyingIdentity w Oᴴ := by
  classical
  ext p q
  by_cases h : p.2=q.2 <;> simp [appendPurifyingIdentity, Matrix.conjTranspose_apply,h,eq_comm]

/-- The tagged product purification compresses every longitudinal
coefficient vector to its exact box dot product times logical Z. -/
theorem productPurificationCode_longitudinal_compression (w g : Fin n → ℝ)
    (hw : ∀ i, |w i| ≤ 1) :
    (productPurificationCode w)ᴴ * appendPurifyingIdentity w (spinPauliJump .z g) *
      productPurificationCode w =
      ((∑ i, g i*w i : ℝ):ℂ) • purificationLogicalZ := by
  ext b c
  rw [productPurificationCode_compression w hw,spinPauliJump_z_eq_diagonal]
  cases b <;> cases c <;>
    simp [purificationLogicalZ,Matrix.diagonal_apply,← Complex.ofReal_mul,← Complex.ofReal_sum,
      spinProductWeight_mean_signal,Finset.sum_neg_distrib]

/-- Transverse physical jumps have zero compression on the tagged
product purification, including arbitrary within-axis correlations. -/
theorem productPurificationCode_transverse_compression (w g : Fin n → ℝ)
    (hw : ∀ i, |w i| ≤ 1) (a : SpinAxis) (ha : a ≠ .z) :
    (productPurificationCode w)ᴴ * appendPurifyingIdentity w (spinPauliJump a g) *
      productPurificationCode w = 0 := by
  ext b c
  rw [productPurificationCode_compression w hw]
  simp [spinPauliJump_transverse_diag a ha]

/-- The exact Knill–Laflamme compression for products of ancilla-extended
physical jumps. The only constraint is the mixed overlap. -/
theorem productPurificationCode_pauli_adjoint_pair_compression
    {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (hxy : ∀ (k : KX) (l : KY), ∑ i, X i k * Y i l * w i = 0)
    (k l : KX ⊕ KY ⊕ KZ) :
    let J := physicalPauliJumps X Y Z
    (productPurificationCode w)ᴴ * ((appendPurifyingIdentity w (J k))ᴴ *
      appendPurifyingIdentity w (J l)) * productPurificationCode w =
      boxProbeExpectation w (J k * J l) • 1 := by
  dsimp only
  rw [appendPurifyingIdentity_conjTranspose,← appendPurifyingIdentity_mul]
  have h (k : KX ⊕ KY ⊕ KZ) : (physicalPauliJumps X Y Z k).IsHermitian := by
    rcases k with k|(k|k) <;> apply spinPauliJump_isHermitian
  rw [(h k).eq]
  exact productPurificationCode_pauli_pair_compression X Y Z w hw hxy k l


end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
