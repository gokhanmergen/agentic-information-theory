import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringTangent
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic

/-! Lifting a strongly differentiable Stinespring step, including a fixed
isometric control, through carried Hilbert registers. -/

open ContinuousLinearMap
open scoped InnerProductSpace TensorProduct InnerProduct

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {E F G Z : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

local instance tensorNormedSpaceReal : NormedSpace ℝ (F ⊗[ℂ] G) where
  toModule := inferInstance
  norm_smul_le r x := by
    rw [← algebraMap_smul ℂ r x]
    change ‖(r : ℂ) • x‖ ≤ ‖r‖ * ‖x‖
    simpa only [Complex.norm_real] using norm_smul_le (r : ℂ) x

/-- Strong differentiation of one Stinespring step tensored with the identity
on the carried register. This uses per-vector differentiation only. -/
theorem strongIsometry_tensor_hasDerivAt
    (V : ℝ → E →ₗᵢ[ℂ] F) (W : E →L[ℂ] F) (ω : ℝ)
    (hV : ∀ x, HasDerivAt (fun t => V t x) (W x) ω) (z : E ⊗[ℂ] G) :
    HasDerivAt (fun t => TensorProduct.mapIsometry (V t) (LinearIsometry.id : G →ₗᵢ[ℂ] G) z)
      (TensorProduct.mapL W (ContinuousLinearMap.id ℂ G) z) ω := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    let L : F →L[ℝ] F ⊗[ℂ] G := ((TensorProduct.mkL ℂ F G).flip y).restrictScalars ℝ
    simpa only [TensorProduct.mapIsometry_apply, TensorProduct.map_tmul, LinearIsometry.coe_toLinearMap,
      LinearIsometry.id_apply, TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply] using
      (show HasDerivAt (fun t => (V t x) ⊗ₜ[ℂ] y) (W x ⊗ₜ[ℂ] y) ω from
        L.hasFDerivAt.comp_hasDerivAt ω (hV x))
  | add x y hx hy =>
    simp only [map_add]
    exact HasDerivAt.fun_add hx hy

/-- A parameter-independent control after the lifted step propagates the
same tangent by composition. -/
theorem strongIsometry_tensor_control_hasDerivAt
    (V : ℝ → E →ₗᵢ[ℂ] F) (W : E →L[ℂ] F) (C : F ⊗[ℂ] G →ₗᵢ[ℂ] Z) (ω : ℝ)
    (hV : ∀ x, HasDerivAt (fun t => V t x) (W x) ω) (z : E ⊗[ℂ] G) :
    HasDerivAt (fun t => C (TensorProduct.mapIsometry (V t) (LinearIsometry.id : G →ₗᵢ[ℂ] G) z))
      (C (TensorProduct.mapL W (ContinuousLinearMap.id ℂ G) z)) ω :=
  (C.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt ω
    (strongIsometry_tensor_hasDerivAt V W ω hV z)

/-- The perpendicular contraction identity is preserved by arbitrary carried
registers and fixed isometric controls. -/
theorem tensor_control_inner_perp
    (V : E →ₗᵢ[ℂ] F) (A : E →L[ℂ] F) (C : F ⊗[ℂ] G →ₗᵢ[ℂ] Z)
    (hA : ∀ x y, ⟪V x, A y⟫_ℂ = 0) (x y : E ⊗[ℂ] G) :
    ⟪C (TensorProduct.mapIsometry V (LinearIsometry.id : G →ₗᵢ[ℂ] G) x),
      C (TensorProduct.mapL A (ContinuousLinearMap.id ℂ G) y)⟫_ℂ = 0 := by
  rw [LinearIsometry.inner_map_map]
  induction x using TensorProduct.inductionOn with
  | tmul vx gx =>
    induction y using TensorProduct.inductionOn with
    | tmul vy gy =>
      simp [TensorProduct.mapIsometry_apply, TensorProduct.map_tmul, TensorProduct.inner_tmul, hA]
    | add _ _ ih₁ ih₂ => simp only [map_add, inner_add_right, ih₁, ih₂, add_zero]
  | add _ _ ih₁ ih₂ => simp only [map_add, inner_add_left, ih₁, ih₂, add_zero]

/-- Applying a lifted operator and then a control costs at most the
operator norm of the unlifted operator. -/
theorem norm_tensor_control_le (A : E →L[ℂ] F) (C : F ⊗[ℂ] G →ₗᵢ[ℂ] Z)
    (x : E ⊗[ℂ] G) :
    ‖C (TensorProduct.mapL A (ContinuousLinearMap.id ℂ G) x)‖ ≤ ‖A‖ * ‖x‖ := by
  rw [LinearIsometry.norm_map]
  apply ((TensorProduct.mapL A (ContinuousLinearMap.id ℂ G)).le_opNorm x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖A‖ * ‖ContinuousLinearMap.id ℂ G‖ := TensorProduct.norm_mapL_le _ _
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
    _ = _ := mul_one _

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
