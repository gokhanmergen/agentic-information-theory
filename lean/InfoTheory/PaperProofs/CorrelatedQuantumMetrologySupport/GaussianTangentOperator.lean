import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianGauge
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The bounded operator representing the strong Gaussian derivative. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [Fintype K]

/-- The Gaussian dilation has a bounded complex-linear strong derivative
whose coordinate action is the translated Gaussian tangent. -/
theorem exists_gaugedGaussianIsometry_strongDerivative (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ : ℝ) (hτ : 0 ≤ τ) (α : K → ℝ) :
    ∃ W : EuclideanSpace ℂ S →L[ℂ] Lp (EuclideanSpace ℂ S) 2 (volume : Measure (K → ℝ)),
      ∀ v, (W v) =ᵐ[volume] gaugedGaussianTangentVector h J τ ω₀ ω₀ α v ∧
        HasDerivAt (fun t => gaugedGaussianIsometry h J τ ω₀ t α v) (W v) ω₀ := by
  let F (t : ℝ) := gaugedGaussianIsometry h J τ ω₀ t α
  let D (v : EuclideanSpace ℂ S) := deriv (fun t => F t v) ω₀
  have hD (v : EuclideanSpace ℂ S) :
      D v =ᵐ[volume] gaugedGaussianTangentVector h J τ ω₀ ω₀ α v ∧
        HasDerivAt (fun t => F t v) (D v) ω₀ := by
    obtain ⟨w, hw, hd⟩ := gaugedGaussianIsometry_hasDerivAt h J τ ω₀ hτ α v
    change HasDerivAt (fun t => F t v) w ω₀ at hd
    have hEq : D v = w := hd.deriv
    rw [hEq]
    exact ⟨hw, hd⟩
  let W : EuclideanSpace ℂ S →ₗ[ℂ] Lp (EuclideanSpace ℂ S) 2 (volume : Measure (K → ℝ)) :=
    { toFun := D
      map_add' := fun v w => by
        have hd := (hD v).2.add (hD w).2
        change HasDerivAt (fun t => F t v + F t w) (D v + D w) ω₀ at hd
        simp only [← LinearIsometry.map_add] at hd
        exact (hD (v+w)).2.unique hd
      map_smul' := fun c v => by
        have hd := (hD v).2.const_smul c
        change HasDerivAt (fun t => c • F t v) (c • D v) ω₀ at hd
        simp only [← LinearIsometry.map_smul] at hd
        exact (hD (c • v)).2.unique hd }
  exact ⟨W.toContinuousLinearMap, hD⟩

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
