import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladSerialSchedule
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliOperationalScaling
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RamseyBlocks

/-! The hybrid finite-time box objective and its operational transfer
from the single Ramsey interrogation by serial replay. -/

open Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ} {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]

/-- The hybrid objective before the universal factor of `e⁻¹`. -/
def pauliHybridObjective (Z : Matrix (Fin n) KZ ℝ) (g : Fin n → ℝ) (t : ℝ) (w : Fin n → ℝ) : ℝ :=
  4*(∑ i, g i*w i)^2*t^2 / (1+4*(∑ k, (∑ i, Z i k*w i)^2)*t)

/-- The exact hybrid objective is maximized over the transverse
box directions, including at longitudinal noise zero. -/
def pauliHybridValues (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ)
    (Z : Matrix (Fin n) KZ ℝ) (g : Fin n → ℝ) (t : ℝ) : Set ℝ :=
  {v | ∃ w : Fin n → ℝ, ‖w‖ ≤ 1 ∧ dephasingFactor (pauliMixedColumns X Y) w = 0 ∧
    v = pauliHybridObjective Z g t w}

/-- The hybrid objective attains its maximum for all nonnegative
interrogation times. -/
theorem pauliHybridValues_isGreatest (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ)
    (Z : Matrix (Fin n) KZ ℝ) (g : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    IsGreatest (pauliHybridValues X Y Z g t) (sSup (pauliHybridValues X Y Z g t)) := by
  let W := dephasingFactor (pauliMixedColumns X Y)
  let Q := pauliHybridObjective Z g t
  let B := {w : Fin n → ℝ | ‖w‖ ≤ 1 ∧ W w=0}
  have hB : IsCompact B := by
    have hW : IsClosed {w : Fin n → ℝ | W w = 0} := isClosed_eq W.continuous continuous_const
    convert (isCompact_closedBall (0 : Fin n → ℝ) 1).inter_right hW using 1
    ext w
    simp [B,Metric.mem_closedBall,dist_zero_right]
  have hLin (f : Fin n → ℝ) : Continuous (fun w : Fin n → ℝ => ∑ i, f i*w i) :=
    continuous_finsetSum Finset.univ (fun i _ => continuous_const.mul (continuous_apply i))
  have hΓ : Continuous (fun w : Fin n → ℝ => ∑ k, (∑ i, Z i k*w i)^2) :=
    continuous_finsetSum Finset.univ (fun k _ => (hLin (fun i => Z i k)).pow 2)
  have hQ : Continuous Q := by
    unfold Q pauliHybridObjective
    apply (((hLin g).pow 2).const_mul 4 |>.mul_const (t^2)).div
      (continuous_const.add ((hΓ.const_mul 4).mul_const t))
    intro w
    have hp : 0 ≤ 4*(∑ k, (∑ i, Z i k*w i)^2)*t := by positivity
    change 1 + 4*(∑ k, (∑ i, Z i k*w i)^2)*t ≠ 0
    exact ne_of_gt (by linarith only [hp])
  obtain ⟨w,hw,hmax⟩ := hB.exists_isMaxOn ⟨0,by simp [B]⟩ hQ.continuousOn
  have h : IsGreatest (pauliHybridValues X Y Z g t) (Q w) := by
    refine ⟨⟨w,hw.1,hw.2,rfl⟩,?_⟩
    rintro _ ⟨u,hu,hWu,rfl⟩
    exact hmax ⟨hu,hWu⟩
  rw [h.csSup_eq]
  exact h

/-- The integer-block lower bound transferred to the exact physical
adaptive supremum, given serial replay of the same physical protocol. -/
theorem pauliHybrid_lower_adaptiveSup_of_serial
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (g : Fin n → ℝ) (ω t : ℝ) (ht : 0 ≤ t)
    (hReplay : ∀ b : ℕ, 0 < b →
      (b:ℝ)*sSup (lindbladAdaptiveInformationValues (spinPauliJump .z g) (physicalPauliJumps X Y Z) ω (t/b)) ≤
        sSup (lindbladAdaptiveInformationValues (spinPauliJump .z g) (physicalPauliJumps X Y Z) ω t)) :
    Real.exp (-1)*sSup (pauliHybridValues X Y Z g t) ≤
      sSup (lindbladAdaptiveInformationValues (spinPauliJump .z g) (physicalPauliJumps X Y Z) ω t) := by
  obtain ⟨w,hw,hW,hwval⟩ := (pauliHybridValues_isGreatest X Y Z g t ht).1
  let Ω := ∑ i, g i*w i
  let Γ := ∑ k, (∑ i, Z i k*w i)^2
  let b := ramseyBlockCount (4*Γ*t)
  have hb : 0 < b := (Nat.succ_pos 0).trans_le (le_max_left _ _)
  have hb' : (b:ℝ) ≠ 0 := by positivity
  have hbox (i : Fin n) : |w i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm w i).trans hw
  have hxy (k : KX) (l : KY) : ∑ i, X i k*Y i l*w i=0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (KX×KY) => v (k,l)) hW
    simpa [pauliMixedColumns] using h
  have hRamsey := pauliRamsey_lower_adaptiveSup X Y Z w g hbox hxy ω (t/b) (by positivity)
  have hScaled := (mul_le_mul_of_nonneg_left hRamsey (by positivity : 0 ≤ (b:ℝ))).trans (hReplay b hb)
  have hScalar := ramseyBlockCount_information_lower_bound t Ω Γ ht (by positivity)
  dsimp only at hScalar
  change _ ≤ (4*Ω^2*t^2/(b:ℝ))*Real.exp (-(4*Γ*t)/b) at hScalar
  rw [hwval]
  refine hScalar.trans ?_
  convert hScaled using 1
  have he : -(4*Γ*t)/(b:ℝ) = -4*Γ*(t/b) := by ring
  rw [he]
  field_simp [hb']
  <;> ring

/-- Theorem 2(c)'s finite-time hybrid bound for the exact adaptive
information supremum. -/
theorem pauliHybrid_lower_adaptiveSup
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (g : Fin n → ℝ) (ω t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-1)*sSup (pauliHybridValues X Y Z g t) ≤
      sSup (lindbladAdaptiveInformationValues (spinPauliJump .z g) (physicalPauliJumps X Y Z) ω t) := by
  letI : Nonempty (LogicalBits n) := ⟨fun _ => false⟩
  exact pauliHybrid_lower_adaptiveSup_of_serial X Y Z g ω t ht
    (lindbladAdaptiveInformation_sup_mul_le _ (spinPauliJump_isHermitian .z g) _ ω t ht)

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
