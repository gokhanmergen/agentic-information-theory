import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoverySuperoperator
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.ControlledTangentProductCompression

/-! Convergence of the exact recovered physical channel and its actual
frequency derivative to the target logical dephasing evolution. -/

open InfoTheory Filter ContinuousLinearMap
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

/-- One-qubit logical signal and longitudinal dephasing on the ordered
tags. -/
def logicalDephasingCLM (Ω Γ ω : ℝ) :
    Matrix Bool Bool ℂ →L[ℝ] Matrix Bool Bool ℂ :=
  matrixLindbladianCLM ((Ω:ℂ) • purificationLogicalZ)
    (fun _ : Unit => (Real.sqrt Γ:ℂ) • purificationLogicalZ) ω

/-- The logical matrix superoperator has exactly the indicated
frequency and dephasing coefficients. -/
theorem logicalDephasingCLM_apply (Ω Γ ω : ℝ) (hΓ : 0 ≤ Γ) (ρ : Matrix Bool Bool ℂ) :
    logicalDephasingCLM Ω Γ ω ρ = logicalDephasingGenerator Ω Γ ω ρ := by
  rw [logicalDephasingCLM,matrixLindbladianCLM_apply,matrixLindbladian]
  simp only [logicalDephasingGenerator,Fintype.sum_unique,matrixDissipator_real_smul,
    Matrix.smul_mul,Matrix.mul_smul,← smul_sub,smul_smul]
  have hs : (Real.sqrt Γ:ℂ)^2 = (Γ:ℂ) := by exact_mod_cast (Real.sq_sqrt hΓ)
  rw [hs]

/-- Exact logical dephasing evolution at a given total interrogation
time. -/
def logicalDephasingEvolution (Ω Γ ω t : ℝ) :
    Matrix Bool Bool ℂ →L[ℝ] Matrix Bool Bool ℂ :=
  NormedSpace.exp (t • logicalDephasingCLM Ω Γ ω)

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

/-- A single physical evolution and fixed readout on the code, on the
entire logical matrix space. -/
def recoveredPhysicalStep (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (V : Matrix S Bool ℂ)
    {d : ℕ} (e : S ≃ Fin d) (D : QuantumChannel d 2) (ω δ : ℝ) :
    Matrix Bool Bool ℂ →L[ℝ] Matrix Bool Bool ℂ :=
  matrixOperatorCompression (matrixSandwichCLM V) (pullbackQubitDecoder e D)
    (matrixLindbladEvolution H J ω δ)

/-- The fixed physical encoder and decoder, with the exact projected
generator, yield convergence of both states and actual frequency
derivatives after arbitrary positive-time subdivision. -/
theorem recoveredPhysicalStep_tendsto (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (V : Matrix S Bool ℂ) {d : ℕ} (e : S ≃ Fin d) (D : QuantumChannel d 2)
    (Ω Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hId : ∀ ρ : Matrix Bool Bool ℂ,
      D.applyMat (Matrix.reindex e e (V*ρ*Vᴴ)) =
        Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm ρ)
    (hGen : ∀ (ω : ℝ) (ρ : Matrix Bool Bool ℂ),
      D.applyMat (Matrix.reindex e e (matrixLindbladian H J ω (V*ρ*Vᴴ))) =
        Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm (logicalDephasingGenerator Ω Γ ω ρ))
    (ω : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ => ((recoveredPhysicalStep H J V e D ω (t/m))^m,
      deriv (fun w : ℝ => (recoveredPhysicalStep H J V e D w (t/m))^m) ω))
      atTop (𝓝 (logicalDephasingEvolution Ω Γ ω t,
        deriv (fun w : ℝ => logicalDephasingEvolution Ω Γ w t) ω)) := by
  let C := matrixOperatorCompression (matrixSandwichCLM V) (pullbackQubitDecoder e D)
  have hC1 : C 1=1 := by
    apply ContinuousLinearMap.ext
    intro ρ
    simp only [C,matrixOperatorCompression_apply,ContinuousLinearMap.one_apply,matrixSandwichCLM_apply,
      pullbackQubitDecoder_apply,hId]
    ext i j
    simp [Matrix.reindex_apply]
  have hCG (w : ℝ) : C (matrixLindbladianCLM H J w) = logicalDephasingCLM Ω Γ w := by
    apply ContinuousLinearMap.ext
    intro ρ
    simp only [C,matrixOperatorCompression_apply,matrixSandwichCLM_apply,matrixLindbladianCLM_apply,
      pullbackQubitDecoder_apply,hGen,logicalDephasingCLM_apply Ω Γ w hΓ]
    ext i j
    simp [Matrix.reindex_apply]
  let G := matrixLindbladianCLM H J 0
  let T := matrixLindbladFrequencyTangent H
  have hG (w : ℝ) : matrixLindbladianCLM H J w = G+w • T := matrixLindbladianCLM_affine H J w
  have hQ (w : ℝ) : C G + w • C T = logicalDephasingCLM Ω Γ w := by rw [← map_smul,← map_add,← hG,hCG]
  have hstep (m : ℕ) (w : ℝ) :
      recoveredPhysicalStep H J V e D w (t/m) =
        C (NormedSpace.exp ((t/m) • (G+w • T))) := by
    rw [← hG]
    rfl
  simp_rw [hstep]
  unfold logicalDephasingEvolution
  simp_rw [← hQ]
  exact tendsto_compressed_exp_pow_and_frequency_deriv C hC1 G T ω ht

/-- The manuscript's explicit tagged product purification realizes
the exact logical state evolution and tangent as a fast-recovery
limit, with a single fixed recovery at every operating frequency. -/
theorem productPurificationCode_recoveredPhysicalStep_tendsto
    {n d : ℕ} {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (w g : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (hxy : ∀ (k : KX) (l : KY), ∑ i, X i k*Y i l*w i=0)
    (e : TaggedPurifiedProbe w ≃ Fin d) :
    let V := productPurificationCode w
    let H := appendPurifyingIdentity w (spinPauliJump .z g)
    let J := fun k => appendPurifyingIdentity w (physicalPauliJumps X Y Z k)
    let Ω := ∑ i, g i*w i
    let Γ := ∑ k, (∑ i, Z i k*w i)^2
    ∃ D : QuantumChannel d 2, ∀ (ω : ℝ) {t : ℝ}, 0 ≤ t →
      Tendsto (fun m : ℕ => ((recoveredPhysicalStep H J V e D ω (t/m))^m,
        deriv (fun v : ℝ => (recoveredPhysicalStep H J V e D v (t/m))^m) ω))
        atTop (𝓝 (logicalDephasingEvolution Ω Γ ω t,
          deriv (fun v : ℝ => logicalDephasingEvolution Ω Γ v t) ω)) := by
  dsimp only
  obtain ⟨D,hId,hGen⟩ := productPurificationCode_has_recovery X Y Z w g hw hxy e
  exact ⟨D,fun ω _ ht => recoveredPhysicalStep_tendsto _ _ _ e D _ _ (by positivity) hId hGen ω ht⟩

end

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
