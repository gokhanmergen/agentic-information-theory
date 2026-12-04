import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladAncilla

/-! A finite basis numbering commutes with the full Lindblad
semigroup, including its Hamiltonian and all jump terms. -/

open ContinuousLinearMap
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S T K : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] [Fintype K]

private theorem matrixReindexCLM_back (e : S ≃ T) (x : Matrix S S ℂ) :
    matrixReindexCLM e.symm (matrixReindexCLM e x) = x := by
  ext i j
  simp [Matrix.reindex_apply]

private def reindexMatrixOperatorHom (e : S ≃ T) :
    (Matrix S S ℂ →L[ℝ] Matrix S S ℂ) →+* (Matrix T T ℂ →L[ℝ] Matrix T T ℂ) where
  toFun := matrixOperatorCompression (matrixReindexCLM e.symm) (matrixReindexCLM e)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    exact matrixReindexCLM_back e.symm x
  map_mul' L P := by
    apply ContinuousLinearMap.ext
    intro x
    change matrixReindexCLM e (L (P (matrixReindexCLM e.symm x))) =
      matrixReindexCLM e (L (matrixReindexCLM e.symm (matrixReindexCLM e (P (matrixReindexCLM e.symm x)))))
    rw [matrixReindexCLM_back]
  map_zero' := map_zero _
  map_add' := map_add _

private theorem reindex_matrixLindbladianCLM (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (e : S ≃ T) (ω : ℝ) :
    reindexMatrixOperatorHom e (matrixLindbladianCLM H J ω) =
      matrixLindbladianCLM (Matrix.reindex e e H) (fun k => Matrix.reindex e e (J k)) ω := by
  let E := Matrix.reindexStarAlgEquiv ℂ ℂ e
  apply ContinuousLinearMap.ext
  intro ρ
  change E (matrixLindbladianCLM H J ω (E.symm ρ)) =
    matrixLindbladianCLM (E H) (fun k => E (J k)) ω ρ
  have h (Q : Matrix S S ℂ) : E Qᴴ = (E Q)ᴴ := map_star E Q
  simp only [matrixLindbladianCLM_apply,matrixLindbladian,matrixDissipator,map_add,map_sum,map_sub,map_mul,
    map_smul,h,StarAlgEquiv.apply_symm_apply]

/-- Reindexing the exact physical semigroup conjugates the entire
channel by the same finite basis equivalence as the generator. -/
theorem matrixLindbladEvolution_reindex (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (e : S ≃ T) (ω τ : ℝ) :
    matrixOperatorCompression (matrixReindexCLM e.symm) (matrixReindexCLM e)
      (matrixLindbladEvolution H J ω τ) =
      matrixLindbladEvolution (Matrix.reindex e e H) (fun k => Matrix.reindex e e (J k)) ω τ := by
  let C := reindexMatrixOperatorHom e
  let F := matrixOperatorCompression (matrixReindexCLM e.symm) (matrixReindexCLM e)
  let A := τ • matrixLindbladianCLM H J ω
  have hp (m : ℕ) : F (A^m) = (F A)^m := map_pow C A m
  have hf : F A = τ • matrixLindbladianCLM (Matrix.reindex e e H) (fun k => Matrix.reindex e e (J k)) ω := by
    change F (τ • matrixLindbladianCLM H J ω) = _
    rw [map_smul]
    exact congrArg (τ • ·) (reindex_matrixLindbladianCLM H J e ω)
  change F (NormedSpace.exp A) = _
  rw [NormedSpace.exp_eq_tsum ℝ,F.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) A)]
  simp_rw [map_smul,hp,hf]
  rw [matrixLindbladEvolution,NormedSpace.exp_eq_tsum ℝ]

/-- A finite basis numbering gives the same physical channel as
exponentiating the numbered generator. -/
theorem numberedLindbladEvolution_eq_reindexed (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    {d : ℕ} (e : S ≃ Fin d) (ω τ : ℝ) :
    numberedLindbladEvolution H J e ω τ =
      matrixLindbladEvolution (Matrix.reindex e e H) (fun k => Matrix.reindex e e (J k)) ω τ :=
  matrixLindbladEvolution_reindex H J e ω τ

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
