import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliAsymptoticLower
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladOperationalBounds

/-! The exact protected Ramsey lower bounds for physical Pauli
information, with the operational boundedness discharged. -/

open Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ} {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]

/-- The protected Ramsey QFI is an operational lower bound for any
box direction satisfying the transverse constraints. -/
theorem pauliRamsey_lower_adaptiveSup
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (w g : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (hxy : ∀ (k : KX) (l : KY), ∑ i, X i k*Y i l*w i=0)
    (ω t : ℝ) (ht : 0 ≤ t) :
    let Ω := ∑ i, g i*w i
    let Γ := ∑ k, (∑ i, Z i k*w i)^2
    4*Ω^2*t^2*Real.exp (-4*Γ*t) ≤
      sSup (lindbladAdaptiveInformationValues (spinPauliJump .z g) (physicalPauliJumps X Y Z) ω t) :=
  pauliRamsey_lower_adaptiveSup_of_bddAbove X Y Z w g hw hxy ω t ht
    (lindbladAdaptiveInformationValues_bddAbove _ (spinPauliJump_isHermitian .z g) _ ω t ht)

/-- The finite-time Heisenberg lower bound in Theorem 2(b), for the
exact adaptive QFI optimum and every operating frequency. -/
theorem pauliHeisenberg_lower_adaptiveSup (X : Matrix (Fin n) KX ℝ)
    (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ) (g : Fin n → ℝ) (ω t : ℝ) (ht : 0 ≤ t) :
    4*(pauliHeisenbergAmplitude X Y Z g)^2*t^2 ≤
      sSup (lindbladAdaptiveInformationValues (spinPauliJump .z g) (physicalPauliJumps X Y Z) ω t) :=
  pauliHeisenbergAmplitude_adaptiveLower_of_bddAbove X Y Z g ω t ht
    (lindbladAdaptiveInformationValues_bddAbove _ (spinPauliJump_isHermitian .z g) _ ω t ht)

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
