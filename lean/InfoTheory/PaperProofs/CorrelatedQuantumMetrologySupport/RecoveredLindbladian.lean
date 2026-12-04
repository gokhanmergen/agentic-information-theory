import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SyndromeChannel

/-! Pulling the physical generator through syndrome recovery yields the
logical dissipators of the compressed jump components. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S I K : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] [Fintype K]

/-- One physical Lindblad dissipator in Schrödinger-picture convention. -/
def matrixDissipator {P : Type*} [Fintype P] (A ρ : Matrix P P ℂ) : Matrix P P ℂ :=
  A*ρ*Aᴴ-(1/2:ℂ) • ((Aᴴ*A)*ρ+ρ*(Aᴴ*A))

/-- The full physical Markovian generator for a Hermitian signal and a
finite set of jumps. -/
def matrixLindbladian {P : Type*} [Fintype P] (H : Matrix P P ℂ) (J : K → Matrix P P ℂ) (ω : ℝ)
    (ρ : Matrix P P ℂ) : Matrix P P ℂ :=
  (-Complex.I*(ω:ℂ)) • (H*ρ-ρ*H)+∑ k, matrixDissipator (J k) ρ

private theorem syndromeExpansion_gram (V : I → Matrix S Bool ℂ) (hV : SyndromeIsometries V)
    (B : I → Matrix Bool Bool ℂ) :
    (∑ i, V i*B i)ᴴ * (∑ j, V j*B j) = ∑ i, (B i)ᴴ*B i := by
  rw [Matrix.conjTranspose_sum,Matrix.sum_mul]
  simp only [Matrix.mul_sum,Matrix.conjTranspose_mul]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : I) : (B i)ᴴ*(V i)ᴴ*(V j*B j) =
      (B i)ᴴ*((V i)ᴴ*V j)*B j := by simp only [Matrix.mul_assoc]
  simp only [h,hV i]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

/-- Syndrome readout of a physical commutator compresses the signal
onto the retained code and kills all its code-to-syndrome terms. -/
theorem syndromeDecoder_commutator (V : I → Matrix S Bool ℂ) (hV : SyndromeIsometries V)
    (j : I) (H : Matrix S S ℂ) (hH : H.IsHermitian) (ρ : Matrix Bool Bool ℂ) :
    syndromeDecoder V (H*(V j*ρ*(V j)ᴴ)-(V j*ρ*(V j)ᴴ)*H) =
      ((V j)ᴴ*H*V j)*ρ-ρ*((V j)ᴴ*H*V j) := by
  change syndromeDecoderLinear V _ = _
  rw [map_sub]
  have hleft : H*(V j*ρ*(V j)ᴴ) = (H*V j)*ρ*(V j)ᴴ := by simp only [Matrix.mul_assoc]
  have hright : (V j*ρ*(V j)ᴴ)*H = V j*ρ*(H*V j)ᴴ := by
    rw [Matrix.conjTranspose_mul,hH.eq,Matrix.mul_assoc]
  change syndromeDecoder V _ - syndromeDecoder V _ = _
  rw [hleft,hright,syndromeDecoder_apply_right_code V hV,syndromeDecoder_apply_left_code V hV,
    Matrix.conjTranspose_mul,hH.eq]
  simp only [Matrix.mul_assoc]

/-- Under a syndrome expansion of the physical jump restricted to the
code, its recovered dissipator is the sum of logical dissipators of
the expansion coefficients. -/
theorem syndromeDecoder_dissipator (V : I → Matrix S Bool ℂ) (hV : SyndromeIsometries V)
    (j : I) (L : Matrix S S ℂ) (B : I → Matrix Bool Bool ℂ) (hB : L*V j = ∑ i, V i*B i)
    (ρ : Matrix Bool Bool ℂ) :
    syndromeDecoder V (matrixDissipator L (V j*ρ*(V j)ᴴ)) = ∑ i, matrixDissipator (B i) ρ := by
  let Q := Lᴴ*L
  have hQ : Q.IsHermitian := by
    change (Lᴴ*L)ᴴ = Lᴴ*L
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hGram : (V j)ᴴ * Q * V j = ∑ i, (B i)ᴴ * B i := by
    rw [← syndromeExpansion_gram V hV B,← hB,Matrix.conjTranspose_mul]
    simp only [Q,Matrix.mul_assoc]
  have hmain : L*(V j*ρ*(V j)ᴴ)*Lᴴ = (L*V j)*ρ*(L*V j)ᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hleft : Q*(V j*ρ*(V j)ᴴ) = (Q*V j)*ρ*(V j)ᴴ := by simp only [Matrix.mul_assoc]
  have hright : (V j*ρ*(V j)ᴴ)*Q = V j*ρ*(Q*V j)ᴴ := by
    rw [Matrix.conjTranspose_mul,hQ.eq,Matrix.mul_assoc]
  change syndromeDecoderLinear V (L*(V j*ρ*(V j)ᴴ)*Lᴴ -
    (1/2:ℂ) • (Q*(V j*ρ*(V j)ᴴ)+(V j*ρ*(V j)ᴴ)*Q)) = _
  rw [map_sub,map_smul,map_add]
  change syndromeDecoder V _ - (1/2:ℂ) • (syndromeDecoder V _+syndromeDecoder V _) = _
  have ha : (V j)ᴴ*Lᴴ*L*V j = ∑ i, (B i)ᴴ*B i := by
    simpa only [Q,Matrix.mul_assoc] using hGram
  rw [hmain,hB,syndromeDecoder_apply_expanded V hV,hleft,hright,
    syndromeDecoder_apply_right_code V hV,syndromeDecoder_apply_left_code V hV,
    Matrix.conjTranspose_mul,hQ.eq,← Matrix.mul_assoc ((V j)ᴴ),← Matrix.mul_assoc ((V j)ᴴ),
    ha,Matrix.sum_mul,Matrix.mul_sum]
  simp only [matrixDissipator,Finset.sum_sub_distrib]
  rw [← Finset.smul_sum,Finset.sum_add_distrib]

/-- A scalar multiple of the identity has zero Lindblad dissipator. -/
theorem matrixDissipator_scalar_unit (c : ℂ) (ρ : Matrix Bool Bool ℂ) :
    matrixDissipator (c • 1) ρ = 0 := by
  unfold matrixDissipator
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,smul_smul,← add_smul]
  have h : star c*c-(1/2:ℂ)*(c*star c+c*star c)=0 := by ring
  rw [← sub_smul,h,zero_smul]

/-- A real multiple of a logical Hermitian jump scales its dissipator
by the square of the amplitude. -/
theorem matrixDissipator_real_smul (a : ℝ) (Z ρ : Matrix Bool Bool ℂ) :
    matrixDissipator ((a:ℂ) • Z) ρ = ((a:ℂ)^2) • matrixDissipator Z ρ := by
  unfold matrixDissipator
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,Complex.conj_ofReal,smul_sub,smul_add]
  congr 2 <;> ring

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
