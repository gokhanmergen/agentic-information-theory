import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.ProductPurificationLeakage

/-! A complete recovery from orthogonal syndrome isometries. The
unused subspace is sent to a fixed logical basis state. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]

/-- The common frame of code and mutually orthogonal syndrome copies. -/
def SyndromeIsometries (V : I → Matrix S Bool ℂ) : Prop :=
  ∀ i j, (V i)ᴴ * V j = if i=j then 1 else 0

/-- Projector onto the code and all occupied syndrome copies. -/
def syndromeSupport (V : I → Matrix S Bool ℂ) : Matrix S S ℂ :=
  ∑ i, V i*(V i)ᴴ

/-- The unused physical subspace beyond the occupied copies. -/
def syndromeRemainder (V : I → Matrix S Bool ℂ) : Matrix S S ℂ :=
  1-syndromeSupport V

theorem syndromeSupport_mul (V : I → Matrix S Bool ℂ) (hV : SyndromeIsometries V) (j : I) :
    syndromeSupport V * V j = V j := by
  unfold syndromeSupport
  rw [Matrix.sum_mul,Finset.sum_eq_single j]
  · rw [Matrix.mul_assoc,hV j j,if_pos rfl,Matrix.mul_one]
  · intro i _ hij
    rw [Matrix.mul_assoc,hV i j,if_neg hij,Matrix.mul_zero]
  · simp

private theorem syndromeSupport_conjTranspose (V : I → Matrix S Bool ℂ) :
    (syndromeSupport V)ᴴ = syndromeSupport V := by
  simp [syndromeSupport,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul]

private theorem syndromeSupport_sq (V : I → Matrix S Bool ℂ) (hV : SyndromeIsometries V) :
    syndromeSupport V*syndromeSupport V = syndromeSupport V := by
  conv_lhs => arg 2; unfold syndromeSupport
  rw [Matrix.mul_sum]
  simp only [← Matrix.mul_assoc,syndromeSupport_mul V hV]
  rfl

theorem syndromeRemainder_mul (V : I → Matrix S Bool ℂ) (hV : SyndromeIsometries V) (j : I) :
    syndromeRemainder V * V j = 0 := by
  rw [syndromeRemainder,Matrix.sub_mul,Matrix.one_mul,syndromeSupport_mul V hV,sub_self]

private theorem syndromeRemainder_conjTranspose (V : I → Matrix S Bool ℂ) :
    (syndromeRemainder V)ᴴ = syndromeRemainder V := by
  simp [syndromeRemainder,syndromeSupport_conjTranspose]

private theorem syndromeRemainder_sq (V : I → Matrix S Bool ℂ) (hV : SyndromeIsometries V) :
    syndromeRemainder V*syndromeRemainder V = syndromeRemainder V := by
  simp [syndromeRemainder,Matrix.sub_mul,Matrix.mul_sub,syndromeSupport_sq V hV]

/-- A row of the unused-space projector, mapped into logical zero. -/
def syndromeCompletionKraus (V : I → Matrix S Bool ℂ) (p : S) : Matrix Bool S ℂ :=
  Matrix.of fun b q => if b=false then syndromeRemainder V p q else 0

private theorem syndromeCompletionKraus_sum (V : I → Matrix S Bool ℂ) :
    (∑ p, (syndromeCompletionKraus V p)ᴴ * syndromeCompletionKraus V p) =
      (syndromeRemainder V)ᴴ * syndromeRemainder V := by
  ext r s
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,syndromeCompletionKraus,
    Matrix.of_apply,Fintype.sum_bool]
  simp

/-- Kraus family for decoding the orthogonal copies and completing
trace preservation on the unused subspace. -/
def syndromeDecoderKraus (V : I → Matrix S Bool ℂ) : I ⊕ S → Matrix Bool S ℂ :=
  Sum.elim (fun i => (V i)ᴴ) (syndromeCompletionKraus V)

/-- The completed recovery is exactly trace-preserving. -/
theorem syndromeDecoderKraus_complete (V : I → Matrix S Bool ℂ) (hV : SyndromeIsometries V) :
    (∑ k, (syndromeDecoderKraus V k)ᴴ * syndromeDecoderKraus V k) = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [syndromeDecoderKraus,Sum.elim_inl,Sum.elim_inr,Matrix.conjTranspose_conjTranspose]
  rw [syndromeCompletionKraus_sum,syndromeRemainder_conjTranspose,syndromeRemainder_sq V hV]
  have h (A : Matrix S S ℂ) : A+(1-A)=1 := by abel
  exact h (syndromeSupport V)

theorem syndromeCompletionKraus_mul (V : I → Matrix S Bool ℂ) (hV : SyndromeIsometries V)
    (p : S) (j : I) :
    syndromeCompletionKraus V p * V j = 0 := by
  ext b c
  simp only [Matrix.mul_apply,syndromeCompletionKraus,Matrix.of_apply,Matrix.zero_apply]
  cases b
  · change (syndromeRemainder V * V j) p c = 0
    simp [syndromeRemainder_mul V hV]
  · simp

/-- The decoding operation with the completed Kraus family. -/
def syndromeDecoder (V : I → Matrix S Bool ℂ) (ρ : Matrix S S ℂ) : Matrix Bool Bool ℂ :=
  ∑ k, syndromeDecoderKraus V k * ρ * (syndromeDecoderKraus V k)ᴴ

/-- Syndrome readout preserves the logical matrix in each copy and
kills cross-syndrome terms. -/
theorem syndromeDecoder_apply_basis (V : I → Matrix S Bool ℂ) (hV : SyndromeIsometries V)
    (i j : I) (B : Matrix Bool Bool ℂ) :
    syndromeDecoder V (V i * B * (V j)ᴴ) = if i=j then B else 0 := by
  unfold syndromeDecoder
  rw [Fintype.sum_sum_type]
  simp only [syndromeDecoderKraus,Sum.elim_inl,Sum.elim_inr,Matrix.conjTranspose_conjTranspose]
  have h (k : I) : (V k)ᴴ*(V i*B*(V j)ᴴ)*V k =
      ((V k)ᴴ*V i)*B*((V j)ᴴ*V k) := by simp only [Matrix.mul_assoc]
  have hg (p : S) : syndromeCompletionKraus V p * (V i * B * (V j)ᴴ) *
      (syndromeCompletionKraus V p)ᴴ = 0 := by
    rw [← Matrix.mul_assoc _ _ (V j)ᴴ,← Matrix.mul_assoc _ (V i),syndromeCompletionKraus_mul V hV]
    simp
  simp only [h,hg,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_eq_single i]
  · rw [hV i i,if_pos rfl,Matrix.one_mul,hV j i]
    by_cases hij : i=j <;> simp [hij,eq_comm]
  · intro k _ hk; rw [hV k i,if_neg hk,Matrix.zero_mul,Matrix.zero_mul]
  · simp

/-- The syndrome readout as a complex-linear operation. -/
def syndromeDecoderLinear (V : I → Matrix S Bool ℂ) : Matrix S S ℂ →ₗ[ℂ] Matrix Bool Bool ℂ where
  toFun := syndromeDecoder V
  map_add' _ _ := by
    simp [syndromeDecoder,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp [syndromeDecoder,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

theorem syndromeDecoder_conjTranspose (V : I → Matrix S Bool ℂ) (R : Matrix S S ℂ) :
    (syndromeDecoder V R)ᴴ = syndromeDecoder V Rᴴ := by
  simp [syndromeDecoder,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- A term connected to a fixed code copy on the right can contribute
only through that copy's compression on the left. -/
theorem syndromeDecoder_apply_right_code (V : I → Matrix S Bool ℂ) (hV : SyndromeIsometries V)
    (j : I) (X : Matrix S Bool ℂ) (ρ : Matrix Bool Bool ℂ) :
    syndromeDecoder V (X*ρ*(V j)ᴴ) = ((V j)ᴴ*X)*ρ := by
  unfold syndromeDecoder
  rw [Fintype.sum_sum_type]
  simp only [syndromeDecoderKraus,Sum.elim_inl,Sum.elim_inr,Matrix.conjTranspose_conjTranspose]
  have h (k : I) : (V k)ᴴ*(X*ρ*(V j)ᴴ)*V k =
      ((V k)ᴴ*X)*ρ*((V j)ᴴ*V k) := by simp only [Matrix.mul_assoc]
  have hg (p : S) : syndromeCompletionKraus V p * (X * ρ * (V j)ᴴ) *
      (syndromeCompletionKraus V p)ᴴ = 0 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.conjTranspose_mul, syndromeCompletionKraus_mul V hV, Matrix.conjTranspose_zero]
    simp
  simp only [h,hg,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_eq_single j]
  · rw [hV j j,if_pos rfl,Matrix.mul_one]
  · intro k _ hk
    rw [hV j k,if_neg (Ne.symm hk),Matrix.mul_zero]
  · simp

/-- The conjugate form of one-sided code compression. -/
theorem syndromeDecoder_apply_left_code (V : I → Matrix S Bool ℂ) (hV : SyndromeIsometries V)
    (i : I) (X : Matrix S Bool ℂ) (ρ : Matrix Bool Bool ℂ) :
    syndromeDecoder V (V i*ρ*Xᴴ) = ρ*(Xᴴ*V i) := by
  have h := congrArg Matrix.conjTranspose (syndromeDecoder_apply_right_code V hV i X ρᴴ)
  simpa [syndromeDecoder_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h

/-- Recovery of a state supported on the common syndrome copies
traces out the copy index while retaining the full logical matrix. -/
theorem syndromeDecoder_apply_expanded (V : I → Matrix S Bool ℂ) (hV : SyndromeIsometries V)
    (A B : I → Matrix Bool Bool ℂ) (ρ : Matrix Bool Bool ℂ) :
    syndromeDecoder V ((∑ i, V i*A i)*ρ*(∑ j, V j*B j)ᴴ) =
      ∑ i, A i*ρ*(B i)ᴴ := by
  have H (i j : I) :
      syndromeDecoder V ((V i*A i)*ρ*(V j*B j)ᴴ) =
        if i=j then A i*ρ*(B j)ᴴ else 0 := by
    have ht : (V i*A i)*ρ*(V j*B j)ᴴ = V i*(A i*ρ*(B j)ᴴ)*(V j)ᴴ := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [ht,syndromeDecoder_apply_basis V hV i j]
  change syndromeDecoderLinear V ((∑ i, V i*A i)*ρ*(∑ j, V j*B j)ᴴ) = _
  rw [Matrix.sum_mul,Matrix.sum_mul,Matrix.conjTranspose_sum]
  simp only [Matrix.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, syndromeDecoder V ((V i*A i)*ρ*(V j*B j)ᴴ)) = _
  simp_rw [H]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp


end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
