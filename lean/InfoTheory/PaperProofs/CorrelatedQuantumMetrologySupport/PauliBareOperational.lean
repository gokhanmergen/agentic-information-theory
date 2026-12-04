import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliOperationalScaling
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.AncillaFreePauli

/-! The saturated Pauli code executes on the physical probes without a
retained ancilla. A one-dimensional ancillary factor in the general
operational definition changes neither the signal nor the controls. -/

open InfoTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

private theorem reindex_punit_append {d : ℕ} (e : S ≃ Fin d) (X : Matrix S S ℂ)
    [DecidableEq (PUnit : Type)] :
    let u := (Equiv.prodPUnit S).trans e
    Matrix.reindex u u (withNoiselessAncilla X) = Matrix.reindex e e X := by
  dsimp only
  ext i j
  change withNoiselessAncilla X (e.symm i,PUnit.unit) (e.symm j,PUnit.unit) = X (e.symm i) (e.symm j)
  simp [withNoiselessAncilla]

private theorem lindbladControlledOutput_punit_append (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    {d : ℕ} (e : S ≃ Fin d) (ω τ : ℝ) (C : ℕ → QuantumChannel d d) (ρ : DensityMatrix d) (m : ℕ)
    [DecidableEq (PUnit : Type)] :
    let u := (Equiv.prodPUnit S).trans e
    lindbladControlledOutput (withNoiselessAncilla H) (fun k => withNoiselessAncilla (J k)) u ω τ C ρ m =
      lindbladControlledOutput H J e ω τ C ρ m := by
  dsimp only
  rw [lindbladControlledOutput_eq_linear,lindbladControlledOutput_eq_linear,reindex_punit_append]
  simp_rw [reindex_punit_append]

set_option maxHeartbeats 850000 in
/-- The exact protected Ramsey lower bound in the saturated case uses
only the probe space and fixed syndrome recovery. -/
theorem pauliBareRamsey_lower_adaptiveSup {n : ℕ}
    {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (w g : Fin n → ℝ) (hw : ∀ i, |w i|=1) (hn : 3 ≤ n)
    (hxy : ∀ (k : KX) (l : KY), ∑ i, X i k*Y i l*w i=0)
    (ω t : ℝ) (ht : 0 ≤ t) :
    let Ω := ∑ i, g i*w i
    let Γ := ∑ k, (∑ i, Z i k*w i)^2
    4*Ω^2*t^2*Real.exp (-4*Γ*t) ≤
      sSup (lindbladAdaptiveInformationValues (spinPauliJump .z g) (physicalPauliJumps X Y Z) ω t) := by
  classical
  dsimp only
  letI : DecidableEq (PUnit : Type) := Classical.decEq _
  let V := ancillaFreePauliCode w
  let hV := ancillaFreePauliCode_isometry w (show 0<n by omega)
  let H := spinPauliJump .z g
  let J := physicalPauliJumps X Y Z
  let d := Fintype.card (LogicalBits n)
  let e := Fintype.equivFin (LogicalBits n)
  let u := (Equiv.prodPUnit (LogicalBits n)).trans e
  obtain ⟨D,hId,hGen⟩ := ancillaFreePauliCode_has_recovery X Y Z w g hw hn hxy e
  have hH : H.IsHermitian := spinPauliJump_isHermitian .z g
  let E := syndromeEncoderChannel e V hV
  let ρ := Bridge.applyDensity E initialRamseyDensity
  let R := composeFixedChannel E D
  let C (r k : ℕ) : QuantumChannel d d := if k<r then R else Bridge.idQuantumChannel d
  have he (r : ℕ) (s : ℝ) : numberedRecoveryOutput H J V e D s t r pauliRamseyInput =
      lindbladControlledOutput H J e s (t/(r+1:ℕ)) (C r) ρ (r+1) :=
    numberedRecoveryOutput_eq_lindbladControlledOutput H J V hV e D s t r
  refine pauliRamsey_lower_of_physical_output_bounds H J V e D _ _ (by positivity) hId hGen ω t ht _ ?_ ?_
  · intro r s
    let state := lindbladControlledDensity H hH J e s (t/(r+1:ℕ)) (by positivity) (C r) ρ (r+1)
    have hs : state.mat = numberedRecoveryOutput H J V e D s t r pauliRamseyInput :=
      (lindbladControlledDensity_mat H hH J e s (t/(r+1:ℕ)) (by positivity) (C r) ρ (r+1)).trans (he r s).symm
    exact hs ▸ ⟨state.posSemidef,state.trace_one⟩
  · intro r B L hB hL
    have eqPath (s : ℝ) := (he r s).trans
      (lindbladControlledOutput_punit_append H J e s (t/(r+1:ℕ)) (C r) ρ (r+1)).symm
    apply le_csSup (lindbladAdaptiveInformationValues_bddAbove H hH J ω t ht)
    let out (s : ℝ) := lindbladControlledOutput (withNoiselessAncilla H)
      (fun k => withNoiselessAncilla (J k)) u s (t/(r+1:ℕ)) (C r) ρ (r+1)
    have eout (s : ℝ) : numberedRecoveryOutput H J V e D s t r pauliRamseyInput = out s := eqPath s
    have hDerivative (i j : Fin d) : HasDerivAt (fun s => out s i j) (B i j) ω :=
      (funext (fun s => congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) (eout s))) ▸ hB i j
    refine ⟨(PUnit : Type),inferInstance,d,r+1,Nat.succ_pos r,u,C r,ρ,B,L,by simp [C],
      hDerivative,?_,congrArg (fun M => sldInformation M L) (eout ω)⟩
    change IsSLD (out ω) B L
    exact eout ω ▸ hL

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
