import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliOperationalLower
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliGram

/-! The common annihilator supplies a noiseless logical Ramsey
protocol at the attained Schur–Hadamard amplitude. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ} {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]

/-- The attained Schur–Hadamard amplitude. The factors already
include the square roots of their physical rates. -/
def pauliHeisenbergAmplitude (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ)
    (Z : Matrix (Fin n) KZ ℝ) (g : Fin n → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ w : Fin n → ℝ, ‖w‖ ≤ 1 ∧ dephasingFactor (pauliOddColumns X Y Z) w=0 ∧
    r=spinDotFunctional g w}

/-- The positive-time Heisenberg lower bound of Theorem 2(b), with its
only operational dependency isolated as boundedness of attainable
information values. -/
theorem pauliHeisenbergAmplitude_adaptiveLower_of_bddAbove
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (g : Fin n → ℝ) (ω t : ℝ) (ht : 0 ≤ t)
    (hb : BddAbove (lindbladAdaptiveInformationValues (spinPauliJump .z g) (physicalPauliJumps X Y Z) ω t)) :
    4*(pauliHeisenbergAmplitude X Y Z g)^2*t^2 ≤
      sSup (lindbladAdaptiveInformationValues (spinPauliJump .z g) (physicalPauliJumps X Y Z) ω t) := by
  let W := pauliOddColumns X Y Z
  obtain ⟨w,_,hw,hW,_,hmax⟩ := dephasingNullBoxGauge 1 zero_lt_one W g
  have hlam : pauliHeisenbergAmplitude X Y Z g = spinDotFunctional g w := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨w,hw,hW,rfl⟩,by rintro _ ⟨z,hz,hzW,rfl⟩; exact hmax z hz hzW⟩
  have hbox (i : Fin n) : |w i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm w i).trans hw
  have hZ (k : KZ) : ∑ i, Z i k*w i=0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (KZ ⊕ KX × KY) => v (Sum.inl k)) hW
    simpa [W,pauliOddColumns] using h
  have hXY (k : KX) (l : KY) : ∑ i, X i k*Y i l*w i=0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (KZ ⊕ KX × KY) => v (Sum.inr (k,l))) hW
    simpa [W,pauliOddColumns] using h
  simpa [hlam,spinDotFunctional_apply,hZ] using pauliRamsey_lower_adaptiveSup_of_bddAbove X Y Z w g hbox hXY ω t ht hb

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
