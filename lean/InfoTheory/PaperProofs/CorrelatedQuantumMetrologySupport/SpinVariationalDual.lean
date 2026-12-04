import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.VariationalMinimax
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! From the attained dual of a graph to the dephasing paper's finite
dimensional coefficients. -/

open ContinuousLinearMap
open scoped BigOperators InnerProductSpace Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ} {K : Type*} [Fintype K]

/-- A coefficient vector as a linear functional on the finite max-norm space. -/
def spinDotFunctional (g : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, g i • ContinuousLinearMap.proj i

@[simp] theorem spinDotFunctional_apply (g w : Fin n → ℝ) :
    spinDotFunctional g w = ∑ i, g i * w i := by
  simp [spinDotFunctional]

/-- The operator norm for the finite max-norm domain is the ℓ¹ coefficient norm. -/
theorem spinDotFunctional_norm (g : Fin n → ℝ) :
    ‖spinDotFunctional g‖ = ∑ i, |g i| := by
  apply le_antisymm
  · apply opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    intro x
    rw [spinDotFunctional_apply, Real.norm_eq_abs, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i) (abs_nonneg _)
  · let e (i : Fin n) : ℝ := if 0 ≤ g i then 1 else -1
    have he : ‖e‖ ≤ (1 : ℝ) := (pi_norm_le_iff_of_nonneg zero_le_one).2
      (fun i => by unfold e; split <;> simp)
    have hval : spinDotFunctional g e = ∑ i, |g i| := by
      rw [spinDotFunctional_apply]
      apply Finset.sum_congr rfl
      intro i _
      unfold e
      split
      · rw [mul_one, abs_of_nonneg (by assumption)]
      · rw [mul_neg, mul_one, abs_of_nonpos (le_of_not_ge (by assumption))]
    have h := (spinDotFunctional g).unit_le_opNorm e he
    rwa [hval, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h

/-- The graph coordinate 2 √(γt) Aᵀw of the manuscript's feasible set. -/
def spinGraphMap (t γ : ℝ) (A : Matrix (Fin n) K ℝ) :
    (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ K :=
  ({ toFun := fun w => WithLp.toLp 2 (fun k => 2 * Real.sqrt (γ*t) * ∑ i, A i k * w i)
     map_add' := fun x y => by
       apply PiLp.ext
       intro k
       simp [Finset.sum_add_distrib, mul_add]
     map_smul' := fun c x => by
       apply PiLp.ext
       intro k
       change (2 * Real.sqrt (γ*t)) * ∑ i, A i k * (c * x i) =
         c * ((2 * Real.sqrt (γ*t)) * ∑ i, A i k * x i)
       simp only [Finset.mul_sum]
       apply Finset.sum_congr rfl
       intro i _
       ring } : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ K).toContinuousLinearMap

@[simp] theorem spinGraphMap_apply (t γ : ℝ) (A : Matrix (Fin n) K ℝ) (w : Fin n → ℝ) (k : K) :
    spinGraphMap t γ A w k = 2 * Real.sqrt (γ*t) * ∑ i, A i k * w i := rfl

/-- The graph constraint is exactly the squared Euclidean norm of the
covariance-factor image, with coefficient 4 γ t. -/
theorem spinGraphMap_norm_sq (t γ : ℝ) (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (w : Fin n → ℝ) :
    ‖spinGraphMap t γ A w‖^2 = 4*γ*t * ∑ k, (∑ i, A i k * w i)^2 := by
  simp only [EuclideanSpace.norm_sq_eq, spinGraphMap_apply, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (mul_nonneg hγ ht), ← Finset.mul_sum]
  ring

/-- The real displacement gauge as a Euclidean dual vector. -/
def spinGaugeDual (t : ℝ) (α : K → ℝ) : EuclideanSpace ℝ K →L[ℝ] ℝ :=
  innerSL ℝ (Real.sqrt t • (WithLp.toLp 2 α : EuclideanSpace ℝ K))

private theorem spinGaugeDual_norm (t : ℝ) (α : K → ℝ) :
    ‖spinGaugeDual t α‖ = Real.sqrt t * Real.sqrt (∑ k, (α k)^2) := by
  rw [spinGaugeDual, innerSL_apply_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    EuclideanSpace.norm_eq]
  simp [sq_abs]

private theorem spinGaugeDual_surjective (t : ℝ) (ht : 0 < t) :
    Function.Surjective (spinGaugeDual (K := K) t) := by
  intro f
  let x := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ K)).symm f
  let a := (Real.sqrt t)⁻¹ • x
  refine ⟨WithLp.ofLp a, ?_⟩
  apply ContinuousLinearMap.ext
  intro y
  change ⟪Real.sqrt t • a,y⟫_ℝ = _
  rw [show Real.sqrt t • a = x by
    dsimp [a]
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 ht).ne', one_smul]]
  exact InnerProductSpace.toDual_symm_apply

private theorem spinGaugeSignal_norm (t γ : ℝ) (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g : Fin n → ℝ) (α : K → ℝ) :
    ‖spinDotFunctional (fun i => 2*t*g i) - spinGaugeDual t α ∘L spinGraphMap t γ A‖ =
      2*t * ∑ i, |g i - Real.sqrt γ * ∑ k, A i k * α k| := by
  have hscalar : Real.sqrt t * Real.sqrt (γ*t) = t * Real.sqrt γ := by
    rw [Real.sqrt_mul hγ]
    calc
      _ = (Real.sqrt t * Real.sqrt t) * Real.sqrt γ := by ring
      _ = _ := by rw [Real.mul_self_sqrt ht]
  have hmap :
      spinDotFunctional (fun i => 2*t*g i) - spinGaugeDual t α ∘L spinGraphMap t γ A =
        spinDotFunctional (fun i => 2*t*(g i - Real.sqrt γ * ∑ k, A i k * α k)) := by
    apply ContinuousLinearMap.ext
    intro x
    let a : Fin n → K → ℝ := fun i k => A i k
    have hdual : (spinGaugeDual t α) (spinGraphMap t γ A x) =
        ∑ i, (2*t*(Real.sqrt γ * ∑ k, a i k * α k))*x i := by
      calc
        _ = ∑ k, Real.sqrt t * α k * (2 * Real.sqrt (γ*t) * ∑ i, a i k * x i) := by
          simp only [spinGaugeDual, innerSL_apply_apply, PiLp.inner_apply, PiLp.smul_apply, Real.inner_apply,
            spinGraphMap_apply, a, smul_eq_mul]
        _ = _ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro k _
          linear_combination (2 * (a i k * α k * x i)) * hscalar
    simp only [sub_apply, comp_apply, spinDotFunctional_apply, hdual]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change 2 * t * g i * x i - (2*t*(Real.sqrt γ * ∑ k, a i k * α k))*x i =
      2 * t * (g i - Real.sqrt γ * ∑ k, a i k * α k) * x i
    ring
  rw [hmap, spinDotFunctional_norm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*t)]

/-- The exact minimal adaptive gauge on the real graph support, with the
paper's ℓ¹ signal norm and Gaussian displacement coefficient. -/
theorem spinAdaptiveGraph_dual_attained (t γ : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g : Fin n → ℝ) :
    let value := sSup {r | ∃ w : Fin n → ℝ, ‖w‖ ≤ 1 ∧ ‖spinGraphMap t γ A w‖ ≤ 1 ∧
      r = 2*t*(∑ i, g i * w i)}
    let objective := fun α : K → ℝ =>
      Real.sqrt t * Real.sqrt (∑ k, (α k)^2) +
        2*t * ∑ i, |g i - Real.sqrt γ * ∑ k, A i k * α k|
    ∃ α, objective α = value ∧ ∀ β, value ≤ objective β := by
  obtain ⟨f,hf,hmin⟩ := maxProduct_graphDual_attained (spinGraphMap t γ A)
    (spinDotFunctional (fun i => 2*t*g i))
  obtain ⟨α,rfl⟩ := spinGaugeDual_surjective t ht f
  have ho (w : Fin n → ℝ) : spinDotFunctional (fun i => 2*t*g i) w = 2*t*(∑ i, g i * w i) := by
    rw [spinDotFunctional_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  refine ⟨α, ?_, fun β => ?_⟩
  · simpa only [ho, spinGaugeDual_norm, spinGaugeSignal_norm t γ ht.le hγ, add_comm] using hf
  · simpa only [ho, spinGaugeDual_norm, spinGaugeSignal_norm t γ ht.le hγ, add_comm] using
      hmin (spinGaugeDual t β)

/-- The exact minimal parallel gauge on the ℓ² graph support. -/
theorem spinParallelGraph_dual_attained (t γ : ℝ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (A : Matrix (Fin n) K ℝ) (g : Fin n → ℝ) :
    let value := sSup {r | ∃ w : Fin n → ℝ, ‖w‖^2 + ‖spinGraphMap t γ A w‖^2 ≤ 1 ∧
      r = 2*t*(∑ i, g i * w i)}
    let objective := fun α : K → ℝ =>
      Real.sqrt (t * (∑ k, (α k)^2) +
        4*t^2 * (∑ i, |g i - Real.sqrt γ * ∑ k, A i k * α k|)^2)
    ∃ α, objective α = value ∧ ∀ β, value ≤ objective β := by
  obtain ⟨f,hf,hmin⟩ := euclideanProduct_graphDual_attained (spinGraphMap t γ A)
    (spinDotFunctional (fun i => 2*t*g i))
  obtain ⟨α,rfl⟩ := spinGaugeDual_surjective t ht f
  have ho (w : Fin n → ℝ) : spinDotFunctional (fun i => 2*t*g i) w = 2*t*(∑ i, g i * w i) := by
    rw [spinDotFunctional_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  have he (β : K → ℝ) :
      Real.sqrt (‖spinDotFunctional (fun i => 2*t*g i) - spinGaugeDual t β ∘L spinGraphMap t γ A‖^2 +
        ‖spinGaugeDual t β‖^2) =
      Real.sqrt (t * (∑ k, (β k)^2) +
        4*t^2 * (∑ i, |g i - Real.sqrt γ * ∑ k, A i k * β k|)^2) := by
    simp only [spinGaugeDual_norm, spinGaugeSignal_norm t γ ht.le hγ, mul_pow, Real.sq_sqrt ht.le,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    congr 1
    ring
  refine ⟨α, ?_, fun β => ?_⟩
  · simpa only [ho,he] using hf
  · simpa only [ho,he] using hmin (spinGaugeDual t β)

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
