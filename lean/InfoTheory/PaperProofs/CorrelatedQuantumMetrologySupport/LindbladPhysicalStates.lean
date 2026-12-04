import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladOperational
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerTangent

/-! The exact Lindblad evolution of a density matrix is a physical
state. This follows by approximating it with exactly trace-preserving
finite Kraus channels. -/

open InfoTheory Filter ContinuousLinearMap
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

/-- The normalized Euler channel with arbitrary physical basis
numbering. -/
def numberedLindbladEulerChannel (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) {d : ℕ} (e : S ≃ Fin d) (ω δ : ℝ) (hδ : 0 ≤ δ) :
    QuantumChannel d d :=
  indexedKrausChannel e e (lindbladEulerKraus H J ω δ)
    (lindbladEulerKraus_complete H hH J ω δ hδ)

/-- Numbering preserves the exact action of a normalized Euler
step. -/
theorem numberedLindbladEulerChannel_apply (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) {d : ℕ} (e : S ≃ Fin d) (ω δ : ℝ) (hδ : 0 ≤ δ)
    (ρ : Matrix S S ℂ) :
    (numberedLindbladEulerChannel H hH J e ω δ hδ).applyMat (Matrix.reindex e e ρ) =
      Matrix.reindex e e (lindbladEulerStep H J ω δ ρ) := by
  rw [numberedLindbladEulerChannel,indexedKrausChannel_apply,lindbladEulerStep_apply_kraus H J ω δ hδ]

private theorem reindex_reindex_symm {d : ℕ} (e : S ≃ Fin d) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.reindex e e (Matrix.reindex e.symm e.symm ρ) = ρ := by
  ext i j
  simp [Matrix.reindex_apply]

set_option maxHeartbeats 650000 in
private theorem density_iteratedEuler_mat (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) {d : ℕ} (e : S ≃ Fin d) (ω δ : ℝ) (hδ : 0 ≤ δ)
    (ρ : DensityMatrix d) (r : ℕ) :
    let C := numberedLindbladEulerChannel H hH J e ω δ hδ
    (((Bridge.applyDensity C)^[r]) ρ).mat = Matrix.reindex e e
      ((lindbladEulerStep H J ω δ ^ r) (Matrix.reindex e.symm e.symm ρ.mat)) := by
  dsimp only
  induction r with
  | zero => simpa using (reindex_reindex_symm e ρ.mat).symm
  | succ r ih =>
    let C := numberedLindbladEulerChannel H hH J e ω δ hδ
    let L := lindbladEulerStep H J ω δ
    let y := Matrix.reindex e.symm e.symm ρ.mat
    have hp : (L^(r+1)) y = L ((L^r) y) := by rw [pow_succ']; rfl
    rw [Function.iterate_succ_apply']
    change C.applyMat ((((Bridge.applyDensity C)^[r]) ρ).mat) = Matrix.reindex e e ((L^(r+1)) y)
    rw [ih,hp]
    exact numberedLindbladEulerChannel_apply H hH J e ω δ hδ _

/-- The exact numbered physical Lindblad evolution preserves
positive semidefiniteness and unit trace at each nonnegative time. -/
theorem numberedLindbladEvolution_properties (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) {d : ℕ} (e : S ≃ Fin d) (ω τ : ℝ) (hτ : 0 ≤ τ)
    (ρ : DensityMatrix d) :
    (numberedLindbladEvolution H J e ω τ ρ.mat).PosSemidef ∧
      (numberedLindbladEvolution H J e ω τ ρ.mat).trace = 1 := by
  let x := Matrix.reindex e.symm e.symm ρ.mat
  let f (m : ℕ) := Matrix.reindex e e ((lindbladEulerStep H J ω (τ/m)^m) x)
  have hPow := (continuous_fst.tendsto _).comp
    (tendsto_lindbladEulerStep_pow_and_frequency_deriv H hH J ω hτ)
  have hLim : Tendsto f atTop (𝓝 (numberedLindbladEvolution H J e ω τ ρ.mat)) :=
    ((matrixReindexCLM e).comp (ContinuousLinearMap.apply ℝ _ x)).continuous.tendsto _ |>.comp hPow
  let D : Set (Matrix (Fin d) (Fin d) ℂ) := {M | M.PosSemidef ∧ M.trace = 1}
  have hClosed : IsClosed D := by
    change IsClosed ({M : Matrix (Fin d) (Fin d) ℂ | M.PosSemidef} ∩ {M | M.trace = 1})
    exact isClosed_setOfPred_posSemidef.inter
      (isClosed_eq (by fun_prop : Continuous (Matrix.trace (R := ℂ) (n := Fin d))) continuous_const)
  apply hClosed.mem_of_tendsto hLim
  apply Eventually.of_forall
  intro m
  let C := numberedLindbladEulerChannel H hH J e ω (τ/m) (by positivity)
  let σ := ((Bridge.applyDensity C)^[m]) ρ
  have he : σ.mat = f m := density_iteratedEuler_mat H hH J e ω (τ/m) (by positivity) ρ m
  exact he ▸ (show σ.mat ∈ D from ⟨σ.posSemidef,σ.trace_one⟩)

/-- Each finite equal-step output, after arbitrary fixed controls,
is a genuine density matrix for every frequency. -/
def lindbladControlledDensity (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) {d : ℕ} (e : S ≃ Fin d) (ω τ : ℝ) (hτ : 0 ≤ τ)
    (C : ℕ → QuantumChannel d d) (ρ : DensityMatrix d) : ℕ → DensityMatrix d
  | 0 => ρ
  | m+1 =>
    let x := lindbladControlledDensity H hH J e ω τ hτ C ρ m
    let y := numberedLindbladEvolution H J e ω τ x.mat
    let hy := numberedLindbladEvolution_properties H hH J e ω τ hτ x
    Bridge.applyDensity (C m) ⟨y,hy.1,hy.2⟩

@[simp] theorem lindbladControlledDensity_mat (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) {d : ℕ} (e : S ≃ Fin d) (ω τ : ℝ) (hτ : 0 ≤ τ)
    (C : ℕ → QuantumChannel d d) (ρ : DensityMatrix d) (m : ℕ) :
    (lindbladControlledDensity H hH J e ω τ hτ C ρ m).mat =
      lindbladControlledOutput H J e ω τ C ρ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [lindbladControlledDensity,lindbladControlledOutput,Bridge.applyDensity,ih]

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
