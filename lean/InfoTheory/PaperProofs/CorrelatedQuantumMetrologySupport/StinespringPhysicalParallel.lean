import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringAncilla
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringParallel

/-! Independent uses as a physical tensor channel on the retained probe
registers, with a mixed entangled input and a noiseless ancilla. -/

open InfoTheory ContinuousLinearMap
open scoped BigOperators InnerProductSpace InnerProduct Matrix TensorProduct

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] {d e : ℕ}

local notation "Probe[" d "]" => EuclideanSpace ℂ (Fin d)
local notation "Output[" d ", " N "]" => PurificationRows (Fin d) N

private def tensorRowsMergeLinear :
    Output[d, E] ⊗[ℂ] Output[e, F] →ₗ[ℂ] Output[d*e, E ⊗[ℂ] F] :=
  TensorProduct.lift
    { toFun := fun x =>
      { toFun := fun y => WithLp.toLp 2 (fun t =>
          x (finProdFinEquiv.symm t).1 ⊗ₜ[ℂ] y (finProdFinEquiv.symm t).2)
        map_add' := fun y z => by apply PiLp.ext; intro t; exact TensorProduct.tmul_add _ _ _
        map_smul' := fun c y => by apply PiLp.ext; intro t; exact TensorProduct.tmul_smul _ _ _ }
      map_add' := fun x z => by
        apply LinearMap.ext
        intro y
        apply PiLp.ext
        intro t
        exact TensorProduct.add_tmul _ _ _
      map_smul' := fun c x => by
        apply LinearMap.ext
        intro y
        apply PiLp.ext
        intro t
        exact (TensorProduct.smul_tmul' _ _ _).symm }

private theorem tensorRowsMergeLinear_tmul (x : Output[d, E]) (y : Output[e, F]) (i : Fin d) (j : Fin e) :
    tensorRowsMergeLinear (x ⊗ₜ[ℂ] y) (finProdFinEquiv (i,j)) = x i ⊗ₜ[ℂ] y j := by
  change x (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 ⊗ₜ[ℂ]
    y (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

private theorem tensorRowsMergeLinear_inner (u v : Output[d, E] ⊗[ℂ] Output[e, F]) :
    ⟪tensorRowsMergeLinear u, tensorRowsMergeLinear v⟫_ℂ = ⟪u,v⟫_ℂ := by
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | tmul z w =>
      rw [TensorProduct.inner_tmul, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
        ← (finProdFinEquiv (m := d) (n := e)).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
      simp only [tensorRowsMergeLinear_tmul, TensorProduct.inner_tmul, Finset.mul_sum]
    | add z w h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
  | add x y h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]

private def tensorRowsMerge :
    Output[d, E] ⊗[ℂ] Output[e, F] →ₗᵢ[ℂ] Output[d*e, E ⊗[ℂ] F] where
  toLinearMap := tensorRowsMergeLinear
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), tensorRowsMergeLinear_inner]

@[simp] private theorem tensorRowsMerge_tmul (x : Output[d, E]) (y : Output[e, F]) (i : Fin d) (j : Fin e) :
    (tensorRowsMerge (d := d) (e := e) (E := E) (F := F)) (x ⊗ₜ[ℂ] y) (finProdFinEquiv (i,j)) =
      x i ⊗ₜ[ℂ] y j :=
  tensorRowsMergeLinear_tmul x y i j

private def tensorProbeMerge : Probe[d] ⊗[ℂ] Probe[e] →ₗᵢ[ℂ] Probe[d*e] :=
  (LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin (d*e) => TensorProduct.lidIsometry ℂ ℂ)
    ).toLinearIsometry.comp tensorRowsMerge

@[simp] private theorem tensorProbeMerge_tmul (x : Probe[d]) (y : Probe[e]) (i : Fin d) (j : Fin e) :
    tensorProbeMerge (x ⊗ₜ[ℂ] y) (finProdFinEquiv (i,j)) = x i * y j := by
  change TensorProduct.lidIsometry ℂ ℂ ((tensorRowsMerge (d := d) (e := e) (E := ℂ) (F := ℂ)) (x ⊗ₜ[ℂ] y) (finProdFinEquiv (i,j))) = _
  rw [tensorRowsMerge_tmul]
  rfl

private theorem tensorProbeMerge_basis (i : Fin d) (j : Fin e) :
    tensorProbeMerge (EuclideanSpace.single i (1:ℂ) ⊗ₜ[ℂ] EuclideanSpace.single j (1:ℂ)) =
      EuclideanSpace.single (finProdFinEquiv (i,j)) (1:ℂ) := by
  apply PiLp.ext
  intro t
  obtain ⟨⟨k,l⟩,rfl⟩ := (finProdFinEquiv (m := d) (n := e)).surjective t
  change tensorProbeMerge (_ ⊗ₜ[ℂ] _) (finProdFinEquiv (k,l)) = _
  rw [tensorProbeMerge_tmul]
  by_cases hk : i = k <;> by_cases hl : j = l <;> simp [PiLp.single_apply, hk, hl, Ne.symm]

private def tensorProbeEquiv : Probe[d] ⊗[ℂ] Probe[e] ≃ₗᵢ[ℂ] Probe[d*e] :=
  LinearIsometryEquiv.ofSurjective tensorProbeMerge (by
    classical
    intro z
    refine ⟨∑ p : Fin d × Fin e, z (finProdFinEquiv p) •
      (EuclideanSpace.single p.1 (1:ℂ) ⊗ₜ[ℂ] EuclideanSpace.single p.2 (1:ℂ)), ?_⟩
    rw [map_sum]
    simp only [map_smul, tensorProbeMerge_basis]
    rw [← (finProdFinEquiv (m := d) (n := e)).symm.sum_comp]
    simp only [Function.comp_def, Equiv.apply_symm_apply]
    apply PiLp.ext
    intro t
    have hindex (x : Fin (d*e)) : finProdFinEquiv (x.divNat, x.modNat) = x :=
      (finProdFinEquiv (m := d) (n := e)).apply_symm_apply x
    simp [Pi.single_apply, hindex])

private theorem tensorProbeEquiv_symm_basis (i : Fin d) (j : Fin e) :
    tensorProbeEquiv.symm (EuclideanSpace.single (finProdFinEquiv (i,j)) (1:ℂ)) =
      EuclideanSpace.single i (1:ℂ) ⊗ₜ[ℂ] EuclideanSpace.single j (1:ℂ) := by
  apply tensorProbeEquiv.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (tensorProbeMerge_basis i j).symm

/-- Retained probe dimension for the tensor of m+1 uses. -/
def parallelProbeDimension (d : ℕ) : ℕ → ℕ
  | 0 => d
  | m+1 => d * parallelProbeDimension d m

theorem parallelProbeDimension_eq_pow (d m : ℕ) :
    parallelProbeDimension d m = d^(m+1) := by
  induction m with
  | zero => simp [parallelProbeDimension]
  | succ m ih =>
    rw [parallelProbeDimension, ih]
    exact (pow_succ' d (m+1)).symm

private def parallelProbeBasis (d : ℕ) :
    (m : ℕ) → ParallelPower (Probe[d]) m ≃ₗᵢ[ℂ] Probe[parallelProbeDimension d m]
  | 0 => LinearIsometryEquiv.refl ℂ _
  | m+1 => (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ _) (parallelProbeBasis d m)).trans
      tensorProbeEquiv

private def parallelOutputRows (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    (m : ℕ) → ParallelPower (Output[d, E]) m →ₗᵢ[ℂ]
      Output[parallelProbeDimension d m, ParallelPower E m]
  | 0 => LinearIsometry.id
  | m+1 => tensorRowsMerge.comp (TensorProduct.mapIsometry LinearIsometry.id (parallelOutputRows d E m))

/-- Physical dilation of the tensor power on the joint probe basis. -/
def parallelPhysicalIsometry (V : Probe[d] →ₗᵢ[ℂ] Output[d, E]) (m : ℕ) :
    Probe[parallelProbeDimension d m] →ₗᵢ[ℂ] Output[parallelProbeDimension d m, ParallelPower E m] :=
  (parallelOutputRows d E m).comp
    ((parallelIsometry V m).comp (parallelProbeBasis d m).symm.toLinearIsometry)

private def parallelPhysicalDerivative (V : Probe[d] →ₗᵢ[ℂ] Output[d, E])
    (W : Probe[d] →L[ℂ] Output[d, E]) (m : ℕ) :
    Probe[parallelProbeDimension d m] →L[ℂ] Output[parallelProbeDimension d m, ParallelPower E m] :=
  (parallelOutputRows d E m).toContinuousLinearMap ∘L (parallelTangent V W m ∘L
    (parallelProbeBasis d m).symm.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem parallelPhysicalIsometry_hasDerivAt
    (V : ℝ → Probe[d] →ₗᵢ[ℂ] Output[d, E]) (W : Probe[d] →L[ℂ] Output[d, E]) (ω : ℝ)
    (hV : ∀ x, HasDerivAt (fun t => V t x) (W x) ω) (m : ℕ) (x : Probe[parallelProbeDimension d m]) :
    HasDerivAt (fun t => parallelPhysicalIsometry (V t) m x)
      (parallelPhysicalDerivative (V ω) W m x) ω :=
  ((parallelOutputRows d E m).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt ω
    (parallelIsometry_hasDerivAt V W ω hV m ((parallelProbeBasis d m).symm x))

private theorem parallelPhysicalDerivative_norm
    (V : Probe[d] →ₗᵢ[ℂ] Output[d, E]) (W : Probe[d] →L[ℂ] Output[d, E]) (m : ℕ) :
    ‖parallelPhysicalDerivative V W m‖ ≤ ‖parallelTangent V W m‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖parallelOutputRows d E m (parallelTangent V W m ((parallelProbeBasis d m).symm x))‖ ≤ _
  rw [LinearIsometry.norm_map, ← (parallelProbeBasis d m).symm.norm_map x]
  exact (parallelTangent V W m).le_opNorm _

private theorem parallelProbeBasis_succ_symm
    (m : ℕ) (i : Fin d) (j : Fin (parallelProbeDimension d m)) :
    (parallelProbeBasis d (m+1)).symm
        (EuclideanSpace.single (finProdFinEquiv (i,j)) (1 : ℂ)) =
      (EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ]
        ((parallelProbeBasis d m).symm (EuclideanSpace.single j (1 : ℂ))) :
        Probe[d] ⊗[ℂ] ParallelPower (Probe[d]) m) := by
  change (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ Probe[d]) (parallelProbeBasis d m)).symm
      (tensorProbeEquiv.symm (EuclideanSpace.single (finProdFinEquiv (i,j)) (1 : ℂ))) = _
  rw [tensorProbeEquiv_symm_basis, TensorProduct.congrIsometry_symm, TensorProduct.congrIsometry_apply,
    TensorProduct.congr_tmul]
  rfl

private theorem parallelPhysicalIsometry_basis_succ
    (V : Probe[d] →ₗᵢ[ℂ] Output[d, E]) (m : ℕ)
    (i r : Fin d) (j s : Fin (parallelProbeDimension d m)) :
    parallelPhysicalIsometry V (m+1)
        (EuclideanSpace.single (finProdFinEquiv (i,j)) (1 : ℂ)) (finProdFinEquiv (r,s)) =
      (V (EuclideanSpace.single i (1 : ℂ)) r ⊗ₜ[ℂ]
        parallelPhysicalIsometry V m (EuclideanSpace.single j (1 : ℂ)) s :
        E ⊗[ℂ] ParallelPower E m) := by
  let X := TensorProduct.mapIsometry V (parallelIsometry V m)
  let Y := TensorProduct.mapIsometry (LinearIsometry.id : Output[d, E] →ₗᵢ[ℂ] Output[d, E])
    (parallelOutputRows d E m)
  let R := tensorRowsMerge (d := d) (e := parallelProbeDimension d m) (E := E) (F := ParallelPower E m)
  change R (Y (X ((parallelProbeBasis d (m+1)).symm
      (EuclideanSpace.single (finProdFinEquiv (i,j)) (1 : ℂ))))) (finProdFinEquiv (r,s)) = _
  rw [parallelProbeBasis_succ_symm]
  simp only [X, Y, R, TensorProduct.mapIsometry_apply, TensorProduct.map_tmul,
    LinearIsometry.coe_toLinearMap, LinearIsometry.id_apply, tensorRowsMerge_tmul]
  rfl

/-- Matrix coefficients of the independent tensor channel. The coefficient
is the product of the one-use coefficients at the individual probe sites. -/
def parallelChannelCoefficient (V : Probe[d] →ₗᵢ[ℂ] Output[d, E]) :
    (m : ℕ) → Fin (parallelProbeDimension d m) → Fin (parallelProbeDimension d m) →
      Fin (parallelProbeDimension d m) → Fin (parallelProbeDimension d m) → ℂ
  | 0, i, j, r, s =>
    ⟪V (EuclideanSpace.single j (1 : ℂ)) s, V (EuclideanSpace.single i (1 : ℂ)) r⟫_ℂ
  | m+1, i, j, r, s =>
    let u := (finProdFinEquiv (m := d) (n := parallelProbeDimension d m)).symm i
    let v := (finProdFinEquiv (m := d) (n := parallelProbeDimension d m)).symm j
    let x := (finProdFinEquiv (m := d) (n := parallelProbeDimension d m)).symm r
    let y := (finProdFinEquiv (m := d) (n := parallelProbeDimension d m)).symm s
    ⟪V (EuclideanSpace.single v.1 (1 : ℂ)) y.1, V (EuclideanSpace.single u.1 (1 : ℂ)) x.1⟫_ℂ *
      parallelChannelCoefficient V m u.2 v.2 x.2 y.2

private theorem parallelPhysicalIsometry_coefficient
    (V : Probe[d] →ₗᵢ[ℂ] Output[d, E]) (m : ℕ)
    (i j r s : Fin (parallelProbeDimension d m)) :
    ⟪parallelPhysicalIsometry V m (EuclideanSpace.single j (1 : ℂ)) s,
      parallelPhysicalIsometry V m (EuclideanSpace.single i (1 : ℂ)) r⟫_ℂ =
      parallelChannelCoefficient V m i j r s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let e : Fin d × Fin (parallelProbeDimension d m) ≃ Fin (parallelProbeDimension d (m+1)) :=
      finProdFinEquiv
    obtain ⟨⟨i₁, i₂⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨j₁, j₂⟩, rfl⟩ := e.surjective j
    obtain ⟨⟨r₁, r₂⟩, rfl⟩ := e.surjective r
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := e.surjective s
    have hu := parallelPhysicalIsometry_basis_succ V m j₁ s₁ j₂ s₂
    have hv := parallelPhysicalIsometry_basis_succ V m i₁ r₁ i₂ r₂
    change ⟪parallelPhysicalIsometry V (m+1) (EuclideanSpace.single (finProdFinEquiv (j₁,j₂)) (1:ℂ))
        (finProdFinEquiv (s₁,s₂)),
      parallelPhysicalIsometry V (m+1) (EuclideanSpace.single (finProdFinEquiv (i₁,i₂)) (1:ℂ))
        (finProdFinEquiv (r₁,r₂))⟫_ℂ = _
    rw [hu, hv, TensorProduct.inner_tmul, ih]
    change _ = ⟪V (EuclideanSpace.single (e.symm (e (j₁,j₂))).1 (1:ℂ)) (e.symm (e (s₁,s₂))).1,
      V (EuclideanSpace.single (e.symm (e (i₁,i₂))).1 (1:ℂ)) (e.symm (e (r₁,r₂))).1⟫_ℂ *
      parallelChannelCoefficient V m (e.symm (e (i₁,i₂))).2 (e.symm (e (j₁,j₂))).2
        (e.symm (e (r₁,r₂))).2 (e.symm (e (s₁,s₂))).2
    simp only [Equiv.symm_apply_apply]

/-- The physical tensor channel tensored with identity on a retained
ancilla, expressed directly on arbitrary mixed input matrices. -/
def parallelChannelWithAncilla (V : Probe[d] →ₗᵢ[ℂ] Output[d, E])
    (m a : ℕ) (ρ : Matrix (Fin (a * parallelProbeDimension d m)) (Fin (a * parallelProbeDimension d m)) ℂ) :
    Matrix (Fin (a * parallelProbeDimension d m)) (Fin (a * parallelProbeDimension d m)) ℂ :=
  Matrix.of fun r s =>
    let x := (finProdFinEquiv (m := a) (n := parallelProbeDimension d m)).symm r
    let y := (finProdFinEquiv (m := a) (n := parallelProbeDimension d m)).symm s
    ∑ i, ∑ j, ρ (stinespringBlockIndex x.1 i) (stinespringBlockIndex y.1 j) *
      parallelChannelCoefficient V m i j x.2 y.2

theorem parallelPhysical_marginalMap_withAncilla
    {N : Type} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    (V : Probe[d] →ₗᵢ[ℂ] Output[d, N]) (m a : ℕ)
    (ρ : Matrix (Fin (a * parallelProbeDimension d m)) (Fin (a * parallelProbeDimension d m)) ℂ) :
    stinespringChannelWithAncilla (parallelPhysicalIsometry V m) ρ = parallelChannelWithAncilla V m a ρ := by
  ext i j
  simp only [stinespringChannelWithAncilla, stinespringMarginalMap, parallelChannelWithAncilla,
    Matrix.of_apply, parallelPhysicalIsometry_coefficient]

/-- The manuscript's sharp parallel bound for the actual independent
tensor channel, an arbitrary mixed entangled input, and any finite noiseless
ancilla. The input of M=m+1 uses is a density matrix on the full system. -/
theorem parallelChannelWithAncilla_information_le
    {N : Type} [NormedAddCommGroup N] [InnerProductSpace ℂ N] [CompleteSpace N]
    (V : ℝ → Probe[d] →ₗᵢ[ℂ] Output[d, N]) (W : Probe[d] →L[ℂ] Output[d, N]) (ω : ℝ)
    (hV : ∀ x, HasDerivAt (fun t => V t x) (W x) ω) (m a : ℕ)
    (ρ : DensityMatrix (a * parallelProbeDimension d m)) :
    let output := fun t => parallelChannelWithAncilla (V t) m a ρ.mat
    ∃ A, (∀ i j, HasDerivAt (fun t => output t i j) (A i j) ω) ∧
      (∃ L, IsSLD (output ω) A L) ∧
      ∀ L, IsSLD (output ω) A L → sldInformation (output ω) L ≤
        4 * ((m+1 : ℝ) * ‖W† ∘L W‖ +
          m * (m+1) * ‖stinespringConnection (V ω) W‖^2) := by
  obtain ⟨A, hA, hL, hb⟩ := stinespringChannelWithAncilla_information_le
    (fun t => parallelPhysicalIsometry (V t) m) (parallelPhysicalDerivative (V ω) W m) ω
    (parallelPhysicalIsometry_hasDerivAt V W ω hV m) ρ
  simp only [parallelPhysical_marginalMap_withAncilla] at hA hL hb
  refine ⟨A, hA, hL, fun L hSLD => (hb L hSLD).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hnorm := parallelPhysicalDerivative_norm (V ω) W m
  have hs : ‖parallelPhysicalDerivative (V ω) W m‖^2 ≤ ‖parallelTangent (V ω) W m‖^2 :=
    pow_le_pow_left₀ (norm_nonneg (parallelPhysicalDerivative (V ω) W m)) hnorm 2
  exact hs.trans (parallelStinespring_derivative_norm_sq_le (V ω) W m)

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
