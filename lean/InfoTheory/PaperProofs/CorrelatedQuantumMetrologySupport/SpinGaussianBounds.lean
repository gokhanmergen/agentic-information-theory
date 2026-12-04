import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianProtocol

/-! Physical scalar normalizations of the Gaussian channel-extension bound
on the entire spin configuration basis. -/

open InfoTheory ContinuousLinearMap
open scoped BigOperators InnerProductSpace InnerProduct Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {d n : ℕ} {K : Type} [Fintype K]

/-- The diagonal eigenvalue of the sum of single-probe Z operators. -/
def spinLinear (v : Fin n → ℝ) (s : Fin n → Bool) : ℝ :=
  ∑ i, (if s i then (1 : ℝ) else -1) * v i

/-- The signal frequency on the entire computational basis, in any order. -/
def spinGaussianSignal (e : Fin d ≃ (Fin n → Bool)) (g : Fin n → ℝ) : Fin d → ℝ :=
  fun s => spinLinear g (e s)

/-- The commuting jump eigenvalues when A is the covariance factor. -/
def spinGaussianJumps (e : Fin d ≃ (Fin n → Bool)) (γ : ℝ) (A : Matrix (Fin n) K ℝ) :
    K → Fin d → ℝ :=
  fun k s => spinLinear (fun i => Real.sqrt γ * A i k) (e s)

/-- Gauge-shifted spatial signal g - √γ Aα. -/
def spinGaussianShift (g : Fin n → ℝ) (γ : ℝ) (A : Matrix (Fin n) K ℝ) (α : K → ℝ) :
    Fin n → ℝ :=
  fun i => g i - Real.sqrt γ * ∑ k, A i k * α k

private theorem gaugedSignal_spinGaussianShift
    (e : Fin d ≃ (Fin n → Bool)) (g : Fin n → ℝ) (γ : ℝ)
    (A : Matrix (Fin n) K ℝ) (α : K → ℝ) (s : Fin d) :
    gaugedSignal (spinGaussianSignal e g) (spinGaussianJumps e γ A) α s =
      spinGaussianSignal e (spinGaussianShift g γ A α) s := by
  unfold gaugedSignal spinGaussianSignal spinGaussianJumps spinGaussianShift spinLinear
  simp_rw [Finset.mul_sum, mul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem norm_reindexed_spinDiagonal (e : Fin d ≃ (Fin n → Bool)) (g : Fin n → ℝ) :
    ‖diagonalProbeMultiplier (fun s => (spinGaussianSignal e g s : ℂ))‖ = ∑ i, |g i| := by
  let R := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let T := diagonalProbeMultiplier (fun s : Fin n → Bool => (spinLinear g s : ℂ))
  have hR (x : EuclideanSpace ℂ (Fin d)) (s : Fin n → Bool) : R x s = x (e.symm s) := rfl
  have hRs (y : EuclideanSpace ℂ (Fin n → Bool)) (i : Fin d) : R.symm y i = y (e i) := by
    have he := congrArg (fun z : EuclideanSpace ℂ (Fin n → Bool) => z (e i)) (R.apply_symm_apply y)
    simpa only [hR, e.symm_apply_apply] using he
  have hconj : diagonalProbeMultiplier (fun s => (spinGaussianSignal e g s : ℂ)) =
      R.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (T ∘L R.toContinuousLinearEquiv.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    change diagonalProbeMultiplier (fun s => (spinGaussianSignal e g s : ℂ)) x i =
      R.symm (T (R x)) i
    rw [diagonalProbeMultiplier_apply, hRs]
    unfold T
    rw [diagonalProbeMultiplier_apply, hR, e.symm_apply_apply]
    rfl
  rw [hconj, opNorm_linearIsometryEquiv_comp, opNorm_comp_linearIsometryEquiv]
  exact norm_spinDiagonal_eq_sum_abs n g

/-- The physical gauge signal norm is the manuscript's ℓ¹ norm. -/
theorem norm_shiftedSpinGaussianSignal
    (e : Fin d ≃ (Fin n → Bool)) (g : Fin n → ℝ) (γ : ℝ)
    (A : Matrix (Fin n) K ℝ) (α : K → ℝ) :
    ‖shiftedSignalOperator (spinGaussianSignal e g) (spinGaussianJumps e γ A) α‖ =
      ∑ i, |spinGaussianShift g γ A α i| := by
  unfold shiftedSignalOperator
  simp only [gaugedSignal_spinGaussianShift]
  exact norm_reindexed_spinDiagonal e _

/-- The gauge-wise part of the unconditional adaptive converse on the
physical spin basis, at exactly t from m equal steps. -/
theorem spinGaussianAdaptive_information_le {a : ℕ}
    (e : Fin d ≃ (Fin n → Bool)) (g : Fin n → ℝ) (γ : ℝ)
    (A : Matrix (Fin n) K ℝ) (α : K → ℝ) (t ω₀ : ℝ) (ht : 0 ≤ t) (m : ℕ) (hm : 0 < m)
    (C : ℕ → QuantumChannel (a*d) (a*d)) (ρ : DensityMatrix (a*d)) :
    let output := fun ω => diagonalControlledOutput (spinGaussianSignal e g)
      (spinGaussianJumps e γ A) ω (t/m) C ρ m
    ∃ B, (∀ i j, HasDerivAt (fun ω => output ω i j) (B i j) ω₀) ∧
      (∃ L, IsSLD (output ω₀) B L) ∧
      ∀ L, IsSLD (output ω₀) B L → sldInformation (output ω₀) L ≤
        (Real.sqrt (t * ∑ k, (α k)^2) + 2*t*(∑ i, |spinGaussianShift g γ A α i|))^2 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have ht' : (m : ℝ) * (t / m) = t := by field_simp
  simpa only [norm_shiftedSpinGaussianSignal, ht'] using
    diagonalControlledOutput_information_le (spinGaussianSignal e g) (spinGaussianJumps e γ A) (t/m) ω₀
      (by positivity) α C ρ m

/-- The gauge-wise part of the unconditional single-interrogation converse
on the physical spin basis. -/
theorem spinGaussianSingleInterrogation_information_le {a : ℕ}
    (e : Fin d ≃ (Fin n → Bool)) (g : Fin n → ℝ) (γ : ℝ)
    (A : Matrix (Fin n) K ℝ) (α : K → ℝ) (t ω₀ : ℝ) (ht : 0 ≤ t)
    (ρ : DensityMatrix (a*d)) :
    let output := fun ω => diagonalDephasingWithAncilla (spinGaussianSignal e g)
      (spinGaussianJumps e γ A) ω t ρ.mat
    ∃ B, (∀ i j, HasDerivAt (fun ω => output ω i j) (B i j) ω₀) ∧
      (∃ L, IsSLD (output ω₀) B L) ∧
      ∀ L, IsSLD (output ω₀) B L → sldInformation (output ω₀) L ≤
        t * (∑ k, (α k)^2) + 4*t^2*(∑ i, |spinGaussianShift g γ A α i|)^2 := by
  simpa only [norm_shiftedSpinGaussianSignal] using
    diagonalDephasingWithAncilla_information_le (spinGaussianSignal e g)
      (spinGaussianJumps e γ A) t ω₀ ht α ρ

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
