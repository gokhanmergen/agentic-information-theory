import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SpinVariationalDual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-! Geometry of the two long-time cases of the dephasing box law. The
factor Aᵀ is kept as a Euclidean map; no pseudoinverse convention is
needed for the proofs. -/

open ContinuousLinearMap
open scoped BigOperators Matrix InnerProductSpace

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ} {K : Type*} [Fintype K]

/-- The undisplaced covariance-factor map from the spatial box into
the Euclidean jump-coordinate space. -/
def dephasingFactor (A : Matrix (Fin n) K ℝ) :
    (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ K := spinGraphMap (1/4) 1 A

@[simp] theorem dephasingFactor_apply (A : Matrix (Fin n) K ℝ) (w : Fin n → ℝ) (k : K) :
    dephasingFactor A w k = ∑ i, A i k*w i := by
  have hfour : Real.sqrt 4 = 2 := by
    convert Real.sqrt_sq (by norm_num : 0 ≤ (2:ℝ)) using 1 <;> norm_num
  simp [dephasingFactor,hfour]

/-- The adjoint coefficient vector, written in the spatial indexing. -/
def dephasingFactorTranspose (A : Matrix (Fin n) K ℝ) (v : EuclideanSpace ℝ K) : Fin n → ℝ :=
  fun i => ∑ k, A i k*v k

/-- The exact real pairing of the covariance factor and its transpose. -/
theorem dephasingFactor_pairing (A : Matrix (Fin n) K ℝ) (w : Fin n → ℝ) (v : EuclideanSpace ℝ K) :
    ⟪dephasingFactor A w,v⟫_ℝ = spinDotFunctional (dephasingFactorTranspose A v) w := by
  have hs (x : ℝ) : (starRingEnd ℝ) x = x := rfl
  simp only [PiLp.inner_apply, RCLike.inner_apply,hs,dephasingFactor_apply,spinDotFunctional_apply,
    dephasingFactorTranspose,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem spinDotFunctional_injective : Function.Injective (spinDotFunctional (n := n)) := by
  intro g z h
  have hh : spinDotFunctional (g-z) = 0 := by
    ext w
    rw [spinDotFunctional_apply]
    have H := congrArg (fun f : (Fin n → ℝ) →L[ℝ] ℝ => f w) h
    change spinDotFunctional g w = spinDotFunctional z w at H
    simp only [spinDotFunctional_apply] at H
    simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,zero_apply]
    exact sub_eq_zero.mpr H
  have hnorm := spinDotFunctional_norm (g-z)
  rw [hh,norm_zero] at hnorm
  have hgz : ∀ i, g i-z i = 0 := by
    intro i
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    have hel := Finset.single_le_sum (f := fun j => |(g-z) j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    rw [← hnorm] at hel
    exact hel
  funext i
  exact sub_eq_zero.mp (hgz i)

/-- The zero-variance support on the box is attained and equals the
least ℓ¹ coefficient of a residual gauge. -/
theorem dephasingNullBoxGauge (γ : ℝ) (hγ : 0 < γ) (A : Matrix (Fin n) K ℝ) (g : Fin n → ℝ) :
    ∃ w : Fin n → ℝ, ∃ α : K → ℝ, ‖w‖ ≤ 1 ∧ dephasingFactor A w = 0 ∧
      (∑ i, |g i-Real.sqrt γ*∑ k, A i k*α k|) = spinDotFunctional g w ∧
      ∀ z : Fin n → ℝ, ‖z‖ ≤ 1 → dephasingFactor A z = 0 →
        spinDotFunctional g z ≤ spinDotFunctional g w := by
  let T := dephasingFactor A
  let U := LinearMap.range T.toLinearMap
  let B : (Fin n → ℝ) →L[ℝ] U := T.toLinearMap.rangeRestrict.toContinuousLinearMap
  obtain ⟨R,hR⟩ := T.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective T.toLinearMap.range_rangeRestrict
  have hBR (v : U) : B (R.toContinuousLinearMap v) = v := LinearMap.congr_fun hR v
  let x := spinDotFunctional g
  let S := {z : Fin n → ℝ | ‖z‖ ≤ 1 ∧ T z=0}
  have hS : IsCompact S := by
    have H : IsClosed {z | T z=0} := isClosed_eq T.continuous continuous_const
    convert (isCompact_closedBall (0 : Fin n → ℝ) 1).inter_right H using 1
    ext z
    simp only [S,Set.mem_setOf_eq,Set.mem_inter_iff,mem_closedBall_zero_iff]
  have hm (z : Fin n → ℝ) : B z=0 ↔ T z=0 := ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  obtain ⟨f,hf,_⟩ := constraintDual_attained_support B R.toContinuousLinearMap hBR x
  simp_rw [hm] at hf
  obtain ⟨w,hw,hmax⟩ := hS.exists_isMaxOn ⟨0,by simp [S]⟩ x.continuous.continuousOn
  have hsup : (sSup {r | ∃ z : Fin n→ℝ, ‖z‖ ≤ 1 ∧ T z=0 ∧ r=x z}) = x w := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨w,hw.1,hw.2,rfl⟩,by rintro _ ⟨z,h₁,h₂,rfl⟩; exact hmax ⟨h₁,h₂⟩⟩
  rw [hsup] at hf
  letI : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  let v := (InnerProductSpace.toDual ℝ U).symm f
  have hv : innerSL ℝ v = f := (InnerProductSpace.toDual ℝ U).apply_symm_apply f
  let α : K → ℝ := fun k => -(v:EuclideanSpace ℝ K) k / Real.sqrt γ
  have hs : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.2 hγ).ne'
  have hα (i : Fin n) : Real.sqrt γ * ∑ k, A i k*α k = -dephasingFactorTranspose A v i := by
    unfold dephasingFactorTranspose
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [α]
    field_simp
  have he : x + f ∘L B = spinDotFunctional (fun i => g i-Real.sqrt γ*∑ k, A i k*α k) := by
    ext z
    rw [← hv,add_apply,comp_apply,innerSL_apply_apply]
    change spinDotFunctional g z + ⟪(v:EuclideanSpace ℝ K), T z⟫_ℝ = _
    rw [real_inner_comm,dephasingFactor_pairing]
    simp only [spinDotFunctional_apply,hα,sub_neg_eq_add,add_mul,Finset.sum_add_distrib]
  refine ⟨w,α,hw.1,hw.2,?_,fun z hz hZ => hmax ⟨hz,hZ⟩⟩
  rw [he,spinDotFunctional_norm] at hf
  exact hf

/-- In the range case there is a noiseful box weight whose signal to
noise ratio equals the squared norm of an exactly cancelling gauge. -/
theorem dephasingRangeBoxGauge (γ : ℝ) (hγ : 0 < γ) (A : Matrix (Fin n) K ℝ) (g : Fin n → ℝ)
    (hg : g ≠ 0) (hrange : ∃ v : EuclideanSpace ℝ K, dephasingFactorTranspose A v = g) :
    ∃ w : Fin n → ℝ, ∃ α : EuclideanSpace ℝ K,
      ‖w‖ ≤ 1 ∧ dephasingFactor A w ≠ 0 ∧
      (∀ i, g i - Real.sqrt γ*dephasingFactorTranspose A α i = 0) ∧
      (spinDotFunctional g w)^2 = γ*‖dephasingFactor A w‖^2*‖α‖^2 := by
  obtain ⟨v,hv⟩ := hrange
  let T := dephasingFactor A
  let U := LinearMap.range T.toLinearMap
  letI : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  let y := U.starProjection v
  have hy : y ∈ U := (U.orthogonalProjectionOnto v).property
  have hperp : v-y ∈ Uᗮ := U.sub_starProjection_mem_orthogonal _
  have hy' : dephasingFactorTranspose A y = g := by
    apply spinDotFunctional_injective
    ext z
    rw [← dephasingFactor_pairing,← hv,← dephasingFactor_pairing]
    have H := Submodule.inner_right_of_mem_orthogonal (show T z ∈ U from ⟨z,rfl⟩) hperp
    rw [inner_sub_right,sub_eq_zero] at H
    exact H.symm
  have hyn : y ≠ 0 := by
    intro he
    apply hg
    rw [← hy',he]
    funext i
    simp [dephasingFactorTranspose]
  obtain ⟨z,hz⟩ := hy
  let b := (1+‖z‖)⁻¹
  let w := b • z
  let α := (Real.sqrt γ)⁻¹ • y
  have hb : 0 < b := by dsimp [b]; positivity
  have hwt : T w = b • y := by change T (b • z) = _; rw [map_smul]; exact congrArg (b • ·) hz
  have hn : ‖w‖ ≤ 1 := by
    change ‖b • z‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb]
    dsimp only [b]
    rw [mul_comm,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hω : spinDotFunctional g w = b*‖y‖^2 := by
    rw [← hy',← dephasingFactor_pairing,hwt,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have hα (i : Fin n) : g i - Real.sqrt γ*dephasingFactorTranspose A α i = 0 := by
    unfold dephasingFactorTranspose
    rw [Finset.mul_sum,← hy']
    change (∑ k, A i k*y k) - ∑ k, Real.sqrt γ*(A i k*((Real.sqrt γ)⁻¹*y k)) = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro k _
    field_simp [((Real.sqrt_pos.2 hγ).ne')]
    ring
  refine ⟨w,α,hn,?_,hα,?_⟩
  · rw [hwt]
    exact smul_ne_zero hb.ne' hyn
  · rw [hω,hwt,norm_smul,Real.norm_eq_abs,abs_of_pos hb]
    have hs : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.2 hγ).ne'
    simp only [α,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Real.sqrt_nonneg γ),mul_pow,inv_pow,
      Real.sq_sqrt hγ.le]
    field_simp

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
