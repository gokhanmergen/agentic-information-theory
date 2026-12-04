import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliRecoveryLimit

/-! The finite recovered iterations are exactly the readout of
physical equal-duration interrogations and fixed intermediate
recovery maps, with the last readout outside the sensing circuit. -/

open InfoTheory ContinuousLinearMap Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

def recoveredInterleavings {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R P : E →L[ℝ] E) (ρ : E) : ℕ → E
  | 0 => ρ
  | r+1 => R (P (recoveredInterleavings R P ρ r))

/-- The output of the admissible physical protocol, with `r+1`
interrogations, `r` interleaved recoveries and no final recovery. -/
def numberedRecoveryOutput (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (V : Matrix S Bool ℂ)
    {d : ℕ} (e : S ≃ Fin d) (D : QuantumChannel d 2) (ω t : ℝ) (r : ℕ) (ρ : Matrix Bool Bool ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  let E := matrixSandwichCLM V
  let Q := pullbackQubitDecoder e D
  let P := matrixLindbladEvolution H J ω (t/(r+1:ℕ))
  matrixReindexCLM e (P (recoveredInterleavings (E.comp Q) P (E ρ) r))

private theorem decode_recovered_powers
    {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (encode : Matrix T T ℂ →L[ℝ] Matrix S S ℂ) (decode : Matrix S S ℂ →L[ℝ] Matrix T T ℂ)
    (P : Matrix S S ℂ →L[ℝ] Matrix S S ℂ) (r : ℕ) (ρ : Matrix T T ℂ) :
    decode (P (recoveredInterleavings (encode.comp decode) P (encode ρ) r)) =
      ((matrixOperatorCompression encode decode P)^(r+1)) ρ := by
  induction r with
  | zero => simp [recoveredInterleavings]
  | succ r ih =>
      have hleft : decode (P (recoveredInterleavings (encode.comp decode) P (encode ρ) (r+1))) =
          matrixOperatorCompression encode decode P
            (decode (P (recoveredInterleavings (encode.comp decode) P (encode ρ) r))) := rfl
      rw [hleft,ih,pow_succ' _ (r+1),ContinuousLinearMap.mul_apply]

/-- Reading the final code from the actual physical output gives
exactly the compressed operator power, for every frequency. -/
theorem numberedRecoveryOutput_readout (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (V : Matrix S Bool ℂ)
    {d : ℕ} (e : S ≃ Fin d) (D : QuantumChannel d 2) (ω t : ℝ) (r : ℕ) (ρ : Matrix Bool Bool ℂ) :
    D.applyMat (numberedRecoveryOutput H J V e D ω t r ρ) =
      Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm
        (((recoveredPhysicalStep H J V e D ω (t/(r+1:ℕ)))^(r+1)) ρ) := by
  let E := matrixSandwichCLM V
  let Q := pullbackQubitDecoder e D
  let P := matrixLindbladEvolution H J ω (t/(r+1:ℕ))
  have h := decode_recovered_powers E Q P r ρ
  let X := P (recoveredInterleavings (E.comp Q) P (E ρ) r)
  have hD : Matrix.reindex finTwoEquiv finTwoEquiv (D.applyMat (Matrix.reindex e e X)) =
      (recoveredPhysicalStep H J V e D ω (t/(r+1:ℕ))^(r+1)) ρ := by
    simpa only [Q,pullbackQubitDecoder_apply,X,recoveredPhysicalStep,E,P] using h
  have hR := congrArg (Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm) hD
  change D.applyMat (Matrix.reindex e e X) = _
  convert hR using 1
  ext i j
  simp [Matrix.reindex_apply]

/-- The parameter-dependent physical semigroup is differentiable
at each fixed interrogation duration. -/
theorem matrixLindbladEvolution_differentiableAt_frequency (H : Matrix S S ℂ)
    (J : K → Matrix S S ℂ) (ω δ : ℝ) :
    DifferentiableAt ℝ (fun w => matrixLindbladEvolution H J w δ) ω := by
  have he : (fun w => matrixLindbladEvolution H J w δ) = fun w =>
      NormedSpace.exp (δ • (matrixLindbladianCLM H J 0+w • matrixLindbladFrequencyTangent H)) :=
    funext fun w => congrArg (fun G => NormedSpace.exp (δ • G)) (matrixLindbladianCLM_affine H J w)
  rw [he]
  exact (hasDerivAt_frequency_exp_tangentLowerLeft
    (matrixLindbladianCLM H J 0) (matrixLindbladFrequencyTangent H) δ ω).differentiableAt

/-- Every finite physical schedule has the actual two-sided frequency
derivative needed for SLD data processing. -/
theorem numberedRecoveryOutput_differentiableAt (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (V : Matrix S Bool ℂ) {d : ℕ} (e : S ≃ Fin d) (D : QuantumChannel d 2)
    (ω t : ℝ) (r : ℕ) (ρ : Matrix Bool Bool ℂ) :
    DifferentiableAt ℝ (fun w => numberedRecoveryOutput H J V e D w t r ρ) ω := by
  let E := matrixSandwichCLM V
  let Q := pullbackQubitDecoder e D
  let P (w : ℝ) := matrixLindbladEvolution H J w (t/(r+1:ℕ))
  have hP : DifferentiableAt ℝ P ω := matrixLindbladEvolution_differentiableAt_frequency H J ω _
  let A : Matrix S S ℂ →L[ℝ] Matrix S S ℂ := E.comp Q
  have hdiff (m : ℕ) :
      DifferentiableAt ℝ (fun w => recoveredInterleavings A (P w) (E ρ) m) ω := by
    induction m with
    | zero => simpa [recoveredInterleavings] using
        (differentiableAt_const : DifferentiableAt ℝ (fun _ : ℝ => E ρ) ω)
    | succ m ih =>
      change DifferentiableAt ℝ (fun w => A (P w (recoveredInterleavings A (P w) (E ρ) m))) ω
      exact A.differentiableAt.comp ω (hP.clm_apply ih)
  change DifferentiableAt ℝ (fun w =>
    matrixReindexCLM e (P w (recoveredInterleavings A (P w) (E ρ) r))) ω
  exact (matrixReindexCLM e).differentiableAt.comp ω (hP.clm_apply (hdiff r))

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
