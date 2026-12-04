import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliRecoveryProtocol
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliLogicalRamsey

/-! The exact finite-output protocol for the multi-axis Lindblad
model. No differentiation in time is part of the definition of QFI. -/

open InfoTheory Filter ContinuousLinearMap
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {P S K : Type*} [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] [Fintype K]

/-- A probe operator tensored with the identity on a physically
retained finite ancilla. -/
def withNoiselessAncilla {A : Type*} [DecidableEq A] (X : Matrix P P ℂ) :
    Matrix (P × A) (P × A) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then X p.1 q.1 else 0

/-- The numbered exact Lindblad sensing step before the next fixed
control. -/
def numberedLindbladEvolution (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    {d : ℕ} (e : S ≃ Fin d) (ω τ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
  (matrixReindexCLM e).comp ((matrixLindbladEvolution H J ω τ).comp (matrixReindexCLM e.symm))

/-- Execute `m` equal exact sensing steps, with a predetermined
control after each intermediate step and the identity after the
last step in an admissible protocol. -/
def lindbladControlledOutput (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    {d : ℕ} (e : S ≃ Fin d) (ω τ : ℝ) (C : ℕ → QuantumChannel d d) (ρ : DensityMatrix d) :
    ℕ → Matrix (Fin d) (Fin d) ℂ
  | 0 => ρ.mat
  | m+1 => C m |>.applyMat
      (numberedLindbladEvolution H J e ω τ (lindbladControlledOutput H J e ω τ C ρ m))

/-- The manuscript's set of attainable SLD information values over
all positive subdivisions, finite noiseless ancillas, mixed input
states, and fixed intermediate CPTP maps. -/
def lindbladAdaptiveInformationValues (H : Matrix P P ℂ) (J : K → Matrix P P ℂ) (ω t : ℝ) : Set ℝ :=
  {v | ∃ (A : Type) (fA : Fintype A) (d m : ℕ), 0 < m ∧
    letI := fA
    letI : DecidableEq A := Classical.decEq A
    ∃ (e : P × A ≃ Fin d) (C : ℕ → QuantumChannel d d) (ρ : DensityMatrix d)
      (B L : Matrix (Fin d) (Fin d) ℂ),
      let H' := withNoiselessAncilla H
      let J' := fun k => withNoiselessAncilla (J k)
      let output := fun s => lindbladControlledOutput H' J' e s (t/m) C ρ m
      C (m-1) = Bridge.idQuantumChannel d ∧
      (∀ i j, HasDerivAt (fun s => output s i j) (B i j) ω) ∧
      IsSLD (output ω) B L ∧ v = sldInformation (output ω) L}

/-- Fixed controls preserve differentiability of the actual
finite-duration state as a function of the estimation parameter. -/
theorem lindbladControlledOutput_differentiableAt (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    {d : ℕ} (e : S ≃ Fin d) (ω τ : ℝ) (C : ℕ → QuantumChannel d d) (ρ : DensityMatrix d) (m : ℕ) :
    DifferentiableAt ℝ (fun w => lindbladControlledOutput H J e w τ C ρ m) ω := by
  induction m with
  | zero => exact (differentiableAt_const ρ.mat : DifferentiableAt ℝ (fun _ : ℝ => ρ.mat) ω)
  | succ m ih =>
    have hs := matrixLindbladEvolution_differentiableAt_frequency H J ω τ
    have hr := (matrixReindexCLM e.symm).differentiableAt.comp ω ih
    have hp := hs.clm_apply hr
    have he := (matrixReindexCLM e).differentiableAt.comp ω hp
    exact (quantumChannelCLM (C m)).differentiableAt.comp ω he |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => (quantumChannelCLM_apply (C m) _).symm)

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
