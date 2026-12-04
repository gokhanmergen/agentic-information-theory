import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveredLindbladian
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LeakageSyndromes

/-! A fixed CPTP syndrome readout realizes the exact compressed Pauli
generator, for arbitrary logical inputs and operating frequencies. -/

open InfoTheory
open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K] [DecidableEq K]

/-- Logical dephasing, with a Hamiltonian coefficient and a summed
longitudinal noise variance. -/
def logicalDephasingGenerator (Ω Γ ω : ℝ) (ρ : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  (-Complex.I*(ω:ℂ)*(Ω:ℂ)) •
    (purificationLogicalZ*ρ-ρ*purificationLogicalZ) +
    (Γ:ℂ) • matrixDissipator purificationLogicalZ ρ

private theorem codeLeakage_orthogonal (V : Matrix S Bool ℂ) (hv : Vᴴ*V=1) (L : Matrix S S ℂ) :
    Vᴴ * codeLeakage V L = 0 := by
  unfold codeLeakage
  rw [← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc Vᴴ V Vᴴ,hv,
    Matrix.one_mul,sub_self,Matrix.zero_mul]

private theorem codeLeakage_split (V : Matrix S Bool ℂ) (L : Matrix S S ℂ) :
    L*V = V*(Vᴴ*L*V) + codeLeakage V L := by
  unfold codeLeakage
  rw [Matrix.sub_mul,Matrix.one_mul]
  simp only [Matrix.mul_assoc,add_sub_cancel]

private def logicalJumpParts {J : Type*} (a : ℝ) (b : J → ℂ) : Option J → Matrix Bool Bool ℂ
  | none => (a:ℂ) • purificationLogicalZ
  | some i => b i • 1

private theorem logicalJumpParts_sum_dissipator {J : Type*} [Fintype J]
    (a : ℝ) (b : J → ℂ) (ρ : Matrix Bool Bool ℂ) :
    (∑ j : Option J, matrixDissipator (logicalJumpParts a b j) ρ) =
      ((a:ℂ)^2) • matrixDissipator purificationLogicalZ ρ := by
  rw [Fintype.sum_option]
  simp only [logicalJumpParts,matrixDissipator_scalar_unit,Finset.sum_const_zero,add_zero]
  exact matrixDissipator_real_smul a purificationLogicalZ ρ

/-- Exact recovery of the physical generator with arbitrary
parameter-independent Hermitian jumps of the stated compression and
common leakage Gram form. The decoder is independent of frequency. -/
theorem exists_syndromeDecoder_logicalDephasing {d : ℕ} (e : S ≃ Fin d)
    (V : Matrix S Bool ℂ) (hv : Vᴴ*V=1) (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) (Ω : ℝ) (a : K → ℝ) (G : Matrix K K ℂ) (hGpos : G.PosSemidef)
    (hHcomp : Vᴴ*H*V=(Ω:ℂ) • purificationLogicalZ)
    (hJcomp : ∀ k, Vᴴ*J k*V=(a k:ℂ) • purificationLogicalZ)
    (hG : ∀ k l, (codeLeakage V (J k))ᴴ*codeLeakage V (J l)=G k l • 1) :
    ∃ D : QuantumChannel d 2,
      (∀ ρ : Matrix Bool Bool ℂ,
        D.applyMat (Matrix.reindex e e (V*ρ*Vᴴ)) =
          Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm ρ) ∧
      ∀ (ω : ℝ) (ρ : Matrix Bool Bool ℂ),
        D.applyMat (Matrix.reindex e e (matrixLindbladian H J ω (V*ρ*Vᴴ))) =
          Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm
            (logicalDephasingGenerator Ω (∑ k, (a k)^2) ω ρ) := by
  classical
  let E k := codeLeakage V (J k)
  let U : Matrix K K ℂ := hGpos.isHermitian.eigenvectorUnitary
  let v := hGpos.isHermitian.eigenvalues
  obtain ⟨hU,hdiag,hpos⟩ : U*Uᴴ=1 ∧ Uᴴ*G*U=Matrix.diagonal (fun k => (v k:ℂ)) ∧ ∀ k, 0≤v k :=
    leakageGram_diagonalize G hGpos
  let F := leakageSyndromeFrame V E U v
  have hF : SyndromeIsometries F :=
    leakageSyndromeFrame_isometries V E G U v hv (fun k => codeLeakage_orthogonal V hv (J k)) hG hdiag
  have hF0 : F none=V := rfl
  let D := syndromeDecoderChannel e F hF
  have hD (R : Matrix S S ℂ) : D.applyMat (Matrix.reindex e e R) =
      Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm (syndromeDecoder F R) := by
    unfold D syndromeDecoderChannel
    rw [indexedKrausChannel_apply]
    rfl
  refine ⟨D,?_,?_⟩
  · intro ρ
    rw [hD,← hF0,syndromeDecoder_apply_basis F hF,if_pos rfl]
  intro ω ρ
  rw [hD]
  congr 1
  have hJump (k : K) :
      syndromeDecoder F (matrixDissipator (J k) (V*ρ*Vᴴ)) =
        ((a k:ℂ)^2) • matrixDissipator purificationLogicalZ ρ := by
    let b (l : {l : K // 0 < v l}) := star (U k l.1)*(Real.sqrt (v l.1):ℂ)
    have hb := normalizedLeakage_reconstruct E G U hU hG v hpos hdiag k
    change (∑ l, b l • normalizedLeakage E U v l)=E k at hb
    have hB : J k*F none = ∑ i, F i * logicalJumpParts (a k) b i := by
      rw [Fintype.sum_option,hF0,codeLeakage_split V (J k),hJcomp k]
      simp only [logicalJumpParts,F,leakageSyndromeFrame,Matrix.mul_smul,Matrix.mul_one]
      exact congrArg (((a k:ℂ) • (V*purificationLogicalZ)) + ·) hb.symm
    rw [← hF0,syndromeDecoder_dissipator F hF none (J k) _ hB,logicalJumpParts_sum_dissipator]
  change syndromeDecoderLinear F (matrixLindbladian H J ω (V*ρ*Vᴴ)) = _
  rw [matrixLindbladian,map_add,map_smul,map_sum]
  change (-Complex.I*(ω:ℂ)) • syndromeDecoder F (H*(V*ρ*Vᴴ)-(V*ρ*Vᴴ)*H) +
    (∑ k, syndromeDecoder F (matrixDissipator (J k) (V*ρ*Vᴴ))) = _
  simp_rw [hJump]
  have hHC : (F none)ᴴ*H*F none=(Ω:ℂ) • purificationLogicalZ := hHcomp
  rw [← hF0,syndromeDecoder_commutator F hF none H hH,hHC]
  simp only [logicalDephasingGenerator,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,smul_smul,
    ← Finset.sum_smul,Complex.ofReal_sum,Complex.ofReal_pow]

/-- The explicit tagged product-purification code has a fixed
numbered CPTP recovery with exactly the claimed physical signal and
the remaining sum of squared longitudinal coefficients. -/
theorem productPurificationCode_has_recovery
    {n d : ℕ} {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (w g : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (hxy : ∀ (k : KX) (l : KY), ∑ i, X i k*Y i l*w i=0)
    (e : TaggedPurifiedProbe w ≃ Fin d) :
    let V := productPurificationCode w
    let H := appendPurifyingIdentity w (spinPauliJump .z g)
    let J := fun k => appendPurifyingIdentity w (physicalPauliJumps X Y Z k)
    ∃ D : QuantumChannel d 2,
      (∀ ρ : Matrix Bool Bool ℂ,
        D.applyMat (Matrix.reindex e e (V*ρ*Vᴴ)) =
          Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm ρ) ∧
      ∀ (ω : ℝ) (ρ : Matrix Bool Bool ℂ),
        D.applyMat (Matrix.reindex e e (matrixLindbladian H J ω (V*ρ*Vᴴ))) =
          Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm
            (logicalDephasingGenerator (∑ i, g i*w i) (∑ k, (∑ i, Z i k*w i)^2) ω ρ) := by
  classical
  dsimp only
  let A := physicalPauliJumps X Y Z
  let V := productPurificationCode w
  let H := appendPurifyingIdentity w (spinPauliJump .z g)
  let J k := appendPurifyingIdentity w (A k)
  let a : KX ⊕ KY ⊕ KZ → ℝ := pauliLogicalCoefficient Z w
  let G : Matrix (KX ⊕ KY ⊕ KZ) (KX ⊕ KY ⊕ KZ) ℂ := Matrix.of fun k l =>
    boxProbeExpectation w (A k*A l)-(a k:ℂ)*(a l:ℂ)
  have hGpos := productPurificationCode_leakage_gram_posSemidef X Y Z w hw hxy
  have hH : H.IsHermitian := by
    change Hᴴ=H
    simp only [H,appendPurifyingIdentity_conjTranspose,(spinPauliJump_isHermitian .z g).eq]
  have hz : (∑ k, (a k)^2) = ∑ k, (∑ i, Z i k*w i)^2 := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [a,pauliLogicalCoefficient]
  rw [← hz]
  exact exists_syndromeDecoder_logicalDephasing e V (productPurificationCode_isometry w hw)
    H hH J (∑ i, g i*w i) a G hGpos (productPurificationCode_longitudinal_compression w g hw)
    (productPurificationCode_pauli_compression X Y Z w hw) (productPurificationCode_leakage_gram X Y Z w hw hxy)

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
