import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliRamseyTransfer
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDChannel

/-! Exact finite-output QFI transfer for the recovered Ramsey
interrogation. -/

open InfoTheory Filter ContinuousLinearMap
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

set_option maxHeartbeats 700000 in
/-- Any uniform bound on the physical finite-output QFIs bounds the
exact limiting Ramsey information. Only data processing for the
fixed finite readout and entrywise state and tangent convergence are
used in transferring it. -/
theorem pauliRamsey_lower_of_physical_output_bounds
    (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (V : Matrix S Bool ℂ)
    {d : ℕ} (e : S ≃ Fin d) (D : QuantumChannel d 2)
    (Ω Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hId : ∀ ρ : Matrix Bool Bool ℂ,
      D.applyMat (Matrix.reindex e e (V*ρ*Vᴴ)) =
        Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm ρ)
    (hGen : ∀ (w : ℝ) (ρ : Matrix Bool Bool ℂ),
      D.applyMat (Matrix.reindex e e (matrixLindbladian H J w (V*ρ*Vᴴ))) =
        Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm (logicalDephasingGenerator Ω Γ w ρ))
    (ω t : ℝ) (ht : 0 ≤ t) (c : ℝ)
    (hρ : ∀ (r : ℕ) (w : ℝ),
      let f := numberedRecoveryOutput H J V e D w t r pauliRamseyInput
      f.PosSemidef ∧ f.trace=1)
    (hQFI : ∀ (r : ℕ) (B L : Matrix (Fin d) (Fin d) ℂ),
      (∀ i j, HasDerivAt (fun w => numberedRecoveryOutput H J V e D w t r pauliRamseyInput i j) (B i j) ω) →
      IsSLD (numberedRecoveryOutput H J V e D ω t r pauliRamseyInput) B L →
      sldInformation (numberedRecoveryOutput H J V e D ω t r pauliRamseyInput) L ≤ c) :
    4*Ω^2*t^2*Real.exp (-4*Γ*t) ≤ c := by
  let p (r : ℕ) (w : ℝ) : DensityMatrix d :=
    ⟨numberedRecoveryOutput H J V e D w t r pauliRamseyInput,(hρ r w).1,(hρ r w).2⟩
  let A (r : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun i j => deriv (fun w => (p r w).mat i j) ω
  have hder (r : ℕ) (i j : Fin d) :
      HasDerivAt (fun w => (p r w).mat i j) (A r i j) ω := by
    have h := (matrixEntryCLM i j).differentiableAt.comp ω
      (numberedRecoveryOutput_differentiableAt H J V e D ω t r pauliRamseyInput)
    exact h.hasDerivAt
  let f (r : ℕ) (w : ℝ) := numberedRecoveryRamseyReadout H J V e D w t r
  let B (r : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j => deriv (fun w => f r w i j) ω
  have hB (r : ℕ) : D.applyMat (A r) = B r := by
    ext i j
    exact (kraus_density_path_hasDerivAt D (p r) ω (A r) (hder r) i j).deriv.symm
  obtain ⟨L,hL,hInfo⟩ := recoveredLimitRamsey_information Ω Γ t ω
  rw [← hInfo]
  refine sld_information_le_of_pointwise_limit (l := atTop) (fun r => f r ω) B
    (ramseyState (recoveredLimitVisibility Ω Γ t ω))
    (ramseyTangent (recoveredLimitVisibility Ω Γ t ω) (-2*Ω*t)) L hL ?_ ?_ c ?_
  · intro i j
    exact (numberedRecoveryRamseyReadout_tendsto H J V e D Ω Γ hΓ hId hGen ω t ht i j).1
  · intro i j
    exact (numberedRecoveryRamseyReadout_tendsto H J V e D Ω Γ hΓ hId hGen ω t ht i j).2
  · apply Eventually.of_forall
    intro r
    obtain ⟨L',M,hL',hM,hD⟩ := sld_information_le_of_kraus_density_path D (p r) ω (A r) (hder r)
    refine ⟨(Bridge.applyDensity D (p r ω)).posSemidef,M,?_,hD.trans (hQFI r (A r) L' (hder r) hL')⟩
    change IsSLD (D.applyMat (p r ω).mat) (B r) M
    rw [← hB r]
    exact hM

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
