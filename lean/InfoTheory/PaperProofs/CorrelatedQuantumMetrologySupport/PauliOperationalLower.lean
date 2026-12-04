import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladPhysicalStates
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliRamseyQFI
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryState

/-! The tagged Pauli recovery protocol is admissible in the exact
operational supremum. -/

open InfoTheory Filter ContinuousLinearMap
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {P S K : Type*} [Fintype P] [DecidableEq P]
  [Fintype S] [DecidableEq S] [Fintype K]

private theorem encodePauliRamsey_apply {d : ℕ} (e : S ≃ Fin d)
    (V : Matrix S Bool ℂ) (hV : Vᴴ*V=1) (ρ : Matrix Bool Bool ℂ) :
    (syndromeEncoderChannel e V hV).applyMat (Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm ρ) =
      Matrix.reindex e e (V*ρ*Vᴴ) := by
  unfold syndromeEncoderChannel
  rw [indexedKrausChannel_apply, Fintype.sum_unique]

private theorem reindex_symm_reindex {T : Type*} (e : S ≃ T) (x : Matrix S S ℂ) :
    Matrix.reindex e.symm e.symm (Matrix.reindex e e x) = x := by
  ext i j
  simp [Matrix.reindex_apply]

private theorem ramseyInput_numbered :
    Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm pauliRamseyInput = initialRamseyDensity.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [initialRamseyDensity,pauliRamseyInput,ramseyState,Matrix.reindex_apply]

set_option maxHeartbeats 650000 in
/-- The fixed encode-after-decode controls give exactly the physical
finite schedule used by the recovery-to-Ramsey limit. -/
theorem numberedRecoveryOutput_eq_lindbladControlledOutput (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (V : Matrix S Bool ℂ) (hV : Vᴴ*V=1) {d : ℕ} (e : S ≃ Fin d) (D : QuantumChannel d 2)
    (ω t : ℝ) (r : ℕ) :
    let E := syndromeEncoderChannel e V hV
    let ρ := Bridge.applyDensity E initialRamseyDensity
    let R := composeFixedChannel E D
    let C : ℕ → QuantumChannel d d := fun k => if k < r then R else Bridge.idQuantumChannel d
    numberedRecoveryOutput H J V e D ω t r pauliRamseyInput =
      lindbladControlledOutput H J e ω (t/(r+1:ℕ)) C ρ (r+1) := by
  dsimp only
  let E := syndromeEncoderChannel e V hV
  let ρ := Bridge.applyDensity E initialRamseyDensity
  let R := composeFixedChannel E D
  let C : ℕ → QuantumChannel d d := fun k => if k < r then R else Bridge.idQuantumChannel d
  let A := (matrixSandwichCLM V).comp (pullbackQubitDecoder e D)
  let τ := t/(r+1:ℕ)
  let T := matrixLindbladEvolution H J ω τ
  let x := matrixSandwichCLM V pauliRamseyInput
  have hR (y : Matrix S S ℂ) : R.applyMat (Matrix.reindex e e y) = Matrix.reindex e e (A y) := by
    rw [show R = composeFixedChannel E D by rfl,composeFixedChannel_apply]
    have hZ : D.applyMat (Matrix.reindex e e y) =
        Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm (pullbackQubitDecoder e D y) := by
      rw [pullbackQubitDecoder_apply]
      exact (reindex_symm_reindex finTwoEquiv (D.applyMat (Matrix.reindex e e y))).symm
    rw [hZ]
    exact encodePauliRamsey_apply e V hV _
  have hT (y : Matrix S S ℂ) :
      numberedLindbladEvolution H J e ω τ (Matrix.reindex e e y) = Matrix.reindex e e (T y) := by
    simp [numberedLindbladEvolution,reindex_symm_reindex,T]
  have hinit : ρ.mat = Matrix.reindex e e x := by
    change E.applyMat initialRamseyDensity.mat = _
    rw [← ramseyInput_numbered]
    exact encodePauliRamsey_apply e V hV _
  have hstep (k : ℕ) (hk : k ≤ r) : lindbladControlledOutput H J e ω τ C ρ k =
      Matrix.reindex e e (recoveredInterleavings A T x k) := by
    induction k with
    | zero => exact hinit
    | succ k ih =>
      rw [lindbladControlledOutput,ih (by omega),hT]
      simp only [C,if_pos (show k<r by omega),recoveredInterleavings,hR]
  change Matrix.reindex e e (T (recoveredInterleavings A T x r)) =
    lindbladControlledOutput H J e ω τ C ρ (r+1)
  rw [lindbladControlledOutput,hstep r le_rfl,hT]
  simp [C,Bridge.idQuantumChannel_applyMat]

private theorem appendPurifyingIdentity_eq_withNoiselessAncilla {n : ℕ} (w : Fin n → ℝ)
    (H : LogicalOperator n) : appendPurifyingIdentity w H =
      @withNoiselessAncilla (LogicalBits n) (PurificationBits w × Bool) (Classical.decEq _) H := by
  classical
  ext p q
  by_cases h : p.2=q.2 <;> simp [appendPurifyingIdentity,withNoiselessAncilla,h]

set_option maxHeartbeats 1600000 in
/-- The exact single protected Ramsey lower bound for the manuscript's
operational information set, after supplying its finite upper bound. -/
theorem pauliRamsey_lower_adaptiveSup_of_bddAbove {n : ℕ}
    {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (w g : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (hxy : ∀ (k : KX) (l : KY), ∑ i, X i k*Y i l*w i=0)
    (ω t : ℝ) (ht : 0 ≤ t)
    (hb : BddAbove (lindbladAdaptiveInformationValues (spinPauliJump .z g) (physicalPauliJumps X Y Z) ω t)) :
    let Ω := ∑ i, g i*w i
    let Γ := ∑ k, (∑ i, Z i k*w i)^2
    4*Ω^2*t^2*Real.exp (-4*Γ*t) ≤
      sSup (lindbladAdaptiveInformationValues (spinPauliJump .z g) (physicalPauliJumps X Y Z) ω t) := by
  classical
  dsimp only
  let fA : Fintype (PurificationBits w × Bool) := inferInstance
  letI := fA
  letI : DecidableEq (PurificationBits w × Bool) := Classical.decEq _
  let V := productPurificationCode w
  let hV := productPurificationCode_isometry w hw
  let H := appendPurifyingIdentity w (spinPauliJump .z g)
  let J := fun k => appendPurifyingIdentity w (physicalPauliJumps X Y Z k)
  let d := Fintype.card (TaggedPurifiedProbe w)
  let e := Fintype.equivFin (TaggedPurifiedProbe w)
  obtain ⟨D,hId,hGen⟩ := productPurificationCode_has_recovery X Y Z w g hw hxy e
  have hH : H.IsHermitian := by
    simp only [Matrix.IsHermitian,H,appendPurifyingIdentity_conjTranspose,(spinPauliJump_isHermitian .z g).eq]
  let E := syndromeEncoderChannel e V hV
  let ρ := Bridge.applyDensity E initialRamseyDensity
  let R := composeFixedChannel E D
  let C (r k : ℕ) : QuantumChannel d d := if k < r then R else Bridge.idQuantumChannel d
  have he (r : ℕ) (s : ℝ) : numberedRecoveryOutput H J V e D s t r pauliRamseyInput =
      lindbladControlledOutput H J e s (t/(r+1:ℕ)) (C r) ρ (r+1) :=
    numberedRecoveryOutput_eq_lindbladControlledOutput H J V hV e D s t r
  refine pauliRamsey_lower_of_physical_output_bounds H J V e D _ _ (by positivity) hId hGen ω t ht _ ?_ ?_
  · intro r s
    let q := lindbladControlledDensity H hH J e s (t/(r+1:ℕ)) (by positivity) (C r) ρ (r+1)
    have heq : q.mat = numberedRecoveryOutput H J V e D s t r pauliRamseyInput := by
      change (lindbladControlledDensity H hH J e s (t/(r+1:ℕ)) _ (C r) ρ (r+1)).mat = _
      rw [lindbladControlledDensity_mat]
      exact (he r s).symm
    exact heq ▸ ⟨q.posSemidef,q.trace_one⟩
  · intro r B L hB hL
    apply le_csSup hb
    refine ⟨PurificationBits w × Bool,fA,d,r+1,Nat.succ_pos r,e,C r,ρ,B,L,?_,?_,?_,?_⟩
    · simp [C]
    · intro i j
      simp only [← appendPurifyingIdentity_eq_withNoiselessAncilla]
      have heq : (fun s => numberedRecoveryOutput H J V e D s t r pauliRamseyInput i j) =
          (fun s => lindbladControlledOutput H J e s (t/(r+1:ℕ)) (C r) ρ (r+1) i j) :=
        funext (fun s => congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) (he r s))
      exact heq ▸ hB i j
    · simp only [← appendPurifyingIdentity_eq_withNoiselessAncilla]
      exact he r ω ▸ hL
    · simp only [← appendPurifyingIdentity_eq_withNoiselessAncilla]
      exact congrArg (fun M => sldInformation M L) (he r ω)

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
