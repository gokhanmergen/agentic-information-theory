import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliLogicalRamsey
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliRecoveryProtocol
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDLimit

/-! Physical Ramsey QFI transfer through the exact finite readout and
the state-and-tangent limit. -/

open Filter ContinuousLinearMap InfoTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

/-- The normalized equatorial logical input. -/
def pauliRamseyInput : Matrix Bool Bool ℂ :=
  Matrix.of fun _ _ => 1/2

/-- The standard numbered Ramsey readout of the exact physical
protocol with one fixed decoder. -/
def numberedRecoveryRamseyReadout (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (V : Matrix S Bool ℂ) {d : ℕ} (e : S ≃ Fin d) (D : QuantumChannel d 2)
    (ω t : ℝ) (r : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  D.applyMat (numberedRecoveryOutput H J V e D ω t r pauliRamseyInput)

private theorem matrixLindbladEvolution_frequency_hasDerivAt
    (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω δ : ℝ) :
    ∃ L : Matrix S S ℂ →L[ℝ] Matrix S S ℂ,
      HasDerivAt (fun w => matrixLindbladEvolution H J w δ) L ω := by
  let G := matrixLindbladianCLM H J 0
  let T := matrixLindbladFrequencyTangent H
  have hpath (w : ℝ) : matrixLindbladEvolution H J w δ =
      NormedSpace.exp (δ • (G + w • T)) :=
    congrArg (fun Z => NormedSpace.exp (δ • Z)) (matrixLindbladianCLM_affine H J w)
  have h := hasDerivAt_frequency_exp_tangentLowerLeft G T δ ω
  rw [← funext hpath] at h
  exact ⟨_,h⟩

private theorem hasDerivAt_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (C : E →L[ℝ] F) (f : ℝ → E) (D : E) (ω : ℝ)
    (h : HasDerivAt f D ω) : HasDerivAt (fun s => C (f s)) (C D) ω :=
  C.hasFDerivAt.comp_hasDerivAt ω h

private theorem deriv_eq_witness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (D : E) (ω : ℝ) (h : HasDerivAt f D ω) : deriv f ω = D := h.deriv

set_option maxHeartbeats 900000 in
/-- Both numbered Ramsey states and actual entrywise frequency
derivatives converge for the physical protocols that omit the last
recovery, with the fixed readout applied to the outputs. -/
theorem numberedRecoveryRamseyReadout_tendsto
    (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (V : Matrix S Bool ℂ)
    {d : ℕ} (e : S ≃ Fin d) (D : QuantumChannel d 2)
    (Ω Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hId : ∀ ρ : Matrix Bool Bool ℂ,
      D.applyMat (Matrix.reindex e e (V*ρ*Vᴴ)) =
        Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm ρ)
    (hGen : ∀ (w : ℝ) (ρ : Matrix Bool Bool ℂ),
      D.applyMat (Matrix.reindex e e (matrixLindbladian H J w (V*ρ*Vᴴ))) =
        Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm (logicalDephasingGenerator Ω Γ w ρ))
    (ω t : ℝ) (ht : 0 ≤ t) (i j : Fin 2) :
    Tendsto (fun r => numberedRecoveryRamseyReadout H J V e D ω t r i j) atTop
      (𝓝 (ramseyState (recoveredLimitVisibility Ω Γ t ω) i j)) ∧
    Tendsto (fun r => deriv (fun w => numberedRecoveryRamseyReadout H J V e D w t r i j) ω) atTop
      (𝓝 (ramseyTangent (recoveredLimitVisibility Ω Γ t ω) (-2*Ω*t) i j)) := by
  let F (r : ℕ) (w : ℝ) := recoveredPhysicalStep H J V e D w (t/(r+1:ℕ))^(r+1)
  let Q (w : ℝ) := logicalDephasingEvolution Ω Γ w t
  let C := (matrixEntryCLM (finTwoEquiv i) (finTwoEquiv j)).comp
    (ContinuousLinearMap.apply ℝ (Matrix Bool Bool ℂ) pauliRamseyInput)
  have h := recoveredPhysicalStep_tendsto H J V e D Ω Γ hΓ hId hGen ω ht
  have hVal : Tendsto (fun r => F r ω) atTop (𝓝 (Q ω)) := by
    simpa only [Function.comp_def,F,Q] using ((continuous_fst.tendsto _).comp h).comp (tendsto_add_atTop_nat 1)
  have hDer : Tendsto (fun r => deriv (F r) ω) atTop (𝓝 (deriv Q ω)) := by
    simpa only [Function.comp_def,F,Q] using ((continuous_snd.tendsto _).comp h).comp (tendsto_add_atTop_nat 1)
  have he (r : ℕ) (w : ℝ) : numberedRecoveryRamseyReadout H J V e D w t r i j = C (F r w) := by
    unfold numberedRecoveryRamseyReadout
    rw [numberedRecoveryOutput_readout]
    rfl
  have hQ (w : ℝ) : C (Q w) = ramseyState (recoveredLimitVisibility Ω Γ t w) i j := by
    have h₁ := congrArg (fun σ : Matrix (Fin 2) (Fin 2) ℂ => σ i j)
      (logicalDephasingEvolution_ramsey Ω Γ w t hΓ)
    exact h₁
  have hd (r : ℕ) : ∃ L : Matrix Bool Bool ℂ →L[ℝ] Matrix Bool Bool ℂ,
      HasDerivAt (F r) L ω := by
    obtain ⟨L,hL⟩ := matrixLindbladEvolution_frequency_hasDerivAt H J ω (t/(r+1:ℕ))
    let B := matrixOperatorCompression (matrixSandwichCLM V) (pullbackQubitDecoder e D)
    have hR : HasDerivAt (fun w => recoveredPhysicalStep H J V e D w (t/(r+1:ℕ))) (B L) ω := by
      change HasDerivAt (fun w => B (matrixLindbladEvolution H J w (t/(r+1:ℕ)))) (B L) ω
      exact @hasDerivAt_map (Matrix S S ℂ →L[ℝ] Matrix S S ℂ)
        (Matrix Bool Bool ℂ →L[ℝ] Matrix Bool Bool ℂ) inferInstance inferInstance inferInstance inferInstance
        B (fun w => matrixLindbladEvolution H J w (t/(r+1:ℕ))) L ω hL
    exact ⟨_,hasDerivAt_pow_tangentLowerLeft (E := Matrix Bool Bool ℂ) hR (r+1)⟩
  obtain ⟨LQ,hdQ⟩ : ∃ L : Matrix Bool Bool ℂ →L[ℝ] Matrix Bool Bool ℂ,
      HasDerivAt Q L ω := matrixLindbladEvolution_frequency_hasDerivAt
      ((Ω:ℂ) • purificationLogicalZ) (fun _ : Unit => (Real.sqrt Γ:ℂ) • purificationLogicalZ) ω t
  have hrd (r : ℕ) : deriv (fun w => numberedRecoveryRamseyReadout H J V e D w t r i j) ω =
      C (deriv (F r) ω) := by
    obtain ⟨L,hL⟩ := hd r
    simp_rw [he]
    rw [deriv_eq_witness (F r) L ω hL]
    exact (hasDerivAt_map C (F r) L ω hL).deriv
  have hld : C (deriv Q ω) =
      ramseyTangent (recoveredLimitVisibility Ω Γ t ω) (-2*Ω*t) i j := by
    rw [deriv_eq_witness Q LQ ω hdQ]
    have h' := hasDerivAt_map C Q LQ ω hdQ
    exact h'.unique (logicalDephasingEvolution_ramsey_hasDerivAt Ω Γ ω t hΓ i j)
  constructor
  · simp_rw [he,← hQ]
    exact (C.continuous.tendsto _).comp hVal
  · simp_rw [hrd,← hld]
    exact (C.continuous.tendsto _).comp hDer

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
