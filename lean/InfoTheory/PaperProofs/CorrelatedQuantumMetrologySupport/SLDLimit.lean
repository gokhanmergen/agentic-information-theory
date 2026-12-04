import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLD

/-! The variational form passes bounds through finite matrix limits at
singular states as well as at full-rank states. -/

open Filter
open scoped BigOperators Matrix Topology ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem traceMul_re_tendsto {J : Type*} {l : Filter J}
    (ρ : J → Matrix ι ι ℂ) (σ X : Matrix ι ι ℂ)
    (hr : ∀ i j, Tendsto (fun m => ρ m i j) l (𝓝 (σ i j))) :
    Tendsto (fun m => (ρ m * X).trace.re) l (𝓝 (σ * X).trace.re) := by
  apply Complex.continuous_re.continuousAt.tendsto.comp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => (hr i j).mul_const (X j i)))

/-- The variational objective of a fixed Hermitian observable passes
through entrywise convergence without a rank condition on the limit. -/
theorem sldObjective_le_of_pointwise_limit {J : Type*} {l : Filter J} [l.NeBot]
    (ρ A : J → Matrix ι ι ℂ) (σ B X : Matrix ι ι ℂ) (hX : X.IsHermitian)
    (hr : ∀ i j, Tendsto (fun m => ρ m i j) l (𝓝 (σ i j)))
    (ha : ∀ i j, Tendsto (fun m => A m i j) l (𝓝 (B i j))) (c : ℝ)
    (h : ∀ᶠ m in l, (ρ m).PosSemidef ∧
      ∃ M, IsSLD (ρ m) (A m) M ∧ sldInformation (ρ m) M ≤ c) :
    sldObjective σ B X ≤ c := by
  have ht : Tendsto (fun m => sldObjective (ρ m) (A m) X) l (𝓝 (sldObjective σ B X)) :=
    ((traceMul_re_tendsto A B X ha).const_mul 2).sub (traceMul_re_tendsto ρ σ (X*X) hr)
  have hc : ∀ᶠ m in l, sldObjective (ρ m) (A m) X ≤ c := h.mono (by
    rintro m ⟨hm,M,hsld,hM⟩
    exact ((sld_variational hm hsld).2 ⟨X,hX,rfl⟩).trans hM)
  exact le_of_tendsto ht hc

/-- The QFI of a finite state and tangent limit is bounded by any
eventually uniform upper bound on the approximating QFI values. -/
theorem sld_information_le_of_pointwise_limit {J : Type*} {l : Filter J} [l.NeBot]
    (ρ A : J → Matrix ι ι ℂ) (σ B L : Matrix ι ι ℂ) (hb : IsSLD σ B L)
    (hr : ∀ i j, Tendsto (fun m => ρ m i j) l (𝓝 (σ i j)))
    (ha : ∀ i j, Tendsto (fun m => A m i j) l (𝓝 (B i j))) (c : ℝ)
    (h : ∀ᶠ m in l, (ρ m).PosSemidef ∧
      ∃ M, IsSLD (ρ m) (A m) M ∧ sldInformation (ρ m) M ≤ c) :
    sldInformation σ L ≤ c := by
  have hz := sld_objective_gap (X := L) hb
  simp only [sub_self, sldInformation, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at hz
  change sldInformation σ L - sldObjective σ B L = 0 at hz
  rw [sub_eq_zero.mp hz]
  exact sldObjective_le_of_pointwise_limit ρ A σ B L hb.1 hr ha c h

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
