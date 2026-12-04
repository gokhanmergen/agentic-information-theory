import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladNumbering
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerZeroGaugeLimit

/-! Operational definitions and finite controlled SLD estimates use
the same physical circuits at each numbering of the retained basis. -/

open InfoTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {P S K : Type*} [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] [Fintype K]

/-- The operational recursion is the linear-controlled finite circuit
with the corresponding numbered physical generator. -/
theorem lindbladControlledOutput_eq_linear (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    {d : ℕ} (e : S ≃ Fin d) (ω τ : ℝ) (C : ℕ → QuantumChannel d d) (ρ : DensityMatrix d) (m : ℕ) :
    lindbladControlledOutput H J e ω τ C ρ m =
      lindbladLinearControlledOutput
        (matrixLindbladEvolution (Matrix.reindex e e H) (fun k => Matrix.reindex e e (J k)) ω τ) C ρ.mat m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [lindbladControlledOutput,lindbladLinearControlledOutput,ih,numberedLindbladEvolution_eq_reindexed,quantumChannelCLM_apply]

/-- The operational information set is bounded independently of the
number of subdivisions, the retained ancilla, and the fixed controls. -/
theorem lindbladAdaptiveInformationValues_bddAbove (H : Matrix P P ℂ) (hH : H.IsHermitian)
    (J : K → Matrix P P ℂ) (ω t : ℝ) (ht : 0 ≤ t) :
    BddAbove (lindbladAdaptiveInformationValues H J ω t) := by
  refine ⟨4*(t*‖H‖)^2,?_⟩
  intro v hv
  rcases hv with ⟨A,fA,d,m,hm,e,C,ρ,B,L,_,hB,hL,rfl⟩
  letI := fA
  letI : DecidableEq A := Classical.decEq A
  let H' := withNoiselessAncilla (A := A) H
  let J' k := withNoiselessAncilla (A := A) (J k)
  let h := Matrix.reindex e e H'
  let j k := Matrix.reindex e e (J' k)
  let τ := t/m
  have hh : h.IsHermitian := by
    change hᴴ=h
    change star ((Matrix.reindexStarAlgEquiv ℂ ℂ e) (withNoiselessAncillaHom H)) = _
    rw [← map_star,← map_star,show star H = H from hH.eq]
    rfl
  have hτ : 0 ≤ τ := by positivity
  have htau : (m:ℝ)*τ=t := by
    have hm' : (m:ℝ) ≠ 0 := by positivity
    exact mul_div_cancel₀ t hm'
  have hre (w : ℝ) : lindbladControlledOutput H' J' e w τ C ρ m =
      lindbladLinearControlledOutput (matrixLindbladEvolution h j w τ) C ρ.mat m :=
    lindbladControlledOutput_eq_linear H' J' e w τ C ρ m
  have hi := lindbladLinearControlledEvolution_information_le h hh j ω τ hτ C ρ m B L
    (by simpa only [← hre] using hB) (by simpa only [← hre] using hL)
  rw [htau,← hre] at hi
  refine hi.trans ?_
  have hnorm : ‖h‖ ≤ ‖H‖ := by
    change ‖Matrix.reindex e e H'‖ ≤ ‖H‖
    rw [norm_matrix_reindex_eq]
    exact norm_withNoiselessAncilla_le H
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm ht) 2) (by norm_num)

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
