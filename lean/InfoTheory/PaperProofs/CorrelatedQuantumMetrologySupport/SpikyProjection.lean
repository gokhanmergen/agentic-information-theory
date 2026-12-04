import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SpikyKernelValues
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The exact orthogonal projection onto the physical spiky kernel. -/

open scoped BigOperators Matrix InnerProductSpace InnerProduct

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ}

/-- The real Euclidean kernel of the physical spiky covariance matrix. -/
def spikyCovarianceKernel (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (n+1))) :=
  (Matrix.toEuclideanLin (spikyCovariance n)).ker

private theorem mem_spikyCovarianceKernel (hn : 0 < n) (x : EuclideanSpace ℝ (Fin (n+1))) :
    x ∈ spikyCovarianceKernel n ↔ ∃ c : ℝ, x=c • WithLp.toLp 2 (spikyKernelVector n) := by
  change (Matrix.toEuclideanLin (spikyCovariance n)) x = 0 ↔ _
  have h : (Matrix.toEuclideanLin (spikyCovariance n)) x =
      WithLp.toLp 2 ((spikyCovariance n).mulVec x.ofLp) := rfl
  rw [h]
  constructor
  · intro hx
    obtain ⟨c,hc⟩ := (spikyCovariance_kernel_iff hn x.ofLp).1 (congrArg WithLp.ofLp hx)
    exact ⟨c,congrArg (WithLp.toLp 2) hc⟩
  · rintro ⟨c,rfl⟩
    have hzero := (spikyCovariance_kernel_iff hn (c • spikyKernelVector n)).2 ⟨c,rfl⟩
    change WithLp.toLp 2 ((spikyCovariance n).mulVec (c • spikyKernelVector n)) =
      WithLp.toLp 2 (0 : Fin (n+1) → ℝ)
    exact congrArg (WithLp.toLp 2) hzero

/-- The exact normalized Euclidean projection in Proposition 2(a),
with the paper's `N` represented by `n+1`. -/
theorem spikyCovariance_normalized_projection_sq (hn : 0 < n) :
    ‖(spikyCovarianceKernel n).starProjection (WithLp.toLp 2 (1 : Fin (n+1) → ℝ))‖^2 / ((n:ℝ)+1) =
      (n:ℝ)*(1+Real.sqrt (2*n-1))^2/(((n:ℝ)+1)*(3*n-1)) := by
  let u : EuclideanSpace ℝ (Fin (n+1)) := WithLp.toLp 2 (spikyKernelVector n)
  let x : EuclideanSpace ℝ (Fin (n+1)) := WithLp.toLp 2 (1 : Fin (n+1) → ℝ)
  let S := spikyCovarianceKernel n
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (3*(n:ℝ)-1)/(4*n) := div_pos (by linarith) (by positivity)
  have hux : ⟪u,x⟫_ℝ = (1+Real.sqrt (2*n-1))/2 := by
    simp only [u,x,PiLp.inner_apply,RCLike.inner_apply,star_trivial,WithLp.ofLp_toLp,Pi.one_apply,
      one_mul,mul_one]
    exact spikyKernelVector_sum hn
  have huu : ⟪u,u⟫_ℝ = (3*(n:ℝ)-1)/(4*n) := by
    simp only [u,PiLp.inner_apply,RCLike.inner_apply,star_trivial,WithLp.ofLp_toLp]
    exact spikyKernelVector_dot_self hn
  let c : ℝ := ⟪u,x⟫_ℝ / ⟪u,u⟫_ℝ
  have hcu : c • u ∈ S := (mem_spikyCovarianceKernel hn _).2 ⟨c,rfl⟩
  have hp : c • u = S.starProjection x := by
    symm
    apply S.eq_starProjection_of_mem_of_inner_eq_zero hcu
    intro y hy
    obtain ⟨a,rfl⟩ := (mem_spikyCovarianceKernel hn y).1 hy
    rw [inner_sub_left,real_inner_smul_right,real_inner_smul_right,real_inner_smul_left]
    change a * ⟪x,u⟫_ℝ - a * (c * ⟪u,u⟫_ℝ)=0
    rw [show ⟪x,u⟫_ℝ = ⟪u,x⟫_ℝ from real_inner_comm _ _]
    have hu : ⟪u,u⟫_ℝ ≠ 0 := by rw [huu]; exact hpos.ne'
    dsimp only [c]
    field_simp
    simp
  change ‖S.starProjection x‖^2 / ((n:ℝ)+1) = _
  rw [← hp,norm_smul,mul_pow,Real.norm_eq_abs, sq_abs,← real_inner_self_eq_norm_sq,show c = ⟪u,x⟫_ℝ / ⟪u,u⟫_ℝ by rfl,hux,huu]
  have h31 : (3*(n:ℝ)-1) ≠ 0 := by linarith
  field_simp
  ring

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
