import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringMarginal
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringTensor
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The channel-extension tangent bound for independent parallel uses.
The cross contraction is formed before any operator norm is taken. -/

open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct TensorProduct

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {E F G J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

private theorem tensor_inner_contract
    (A B : E →L[ℂ] F) (C D : G →L[ℂ] J) (X : E →L[ℂ] E) (Y : G →L[ℂ] G)
    (hX : ∀ x y, ⟪A x, B y⟫_ℂ = ⟪x, X y⟫_ℂ)
    (hY : ∀ x y, ⟪C x, D y⟫_ℂ = ⟪x, Y y⟫_ℂ) (u v : E ⊗[ℂ] G) :
    ⟪TensorProduct.mapL A C u, TensorProduct.mapL B D v⟫_ℂ =
      ⟪u, TensorProduct.mapL X Y v⟫_ℂ := by
  induction u using TensorProduct.inductionOn with
  | tmul u₁ u₂ =>
    induction v using TensorProduct.inductionOn with
    | tmul v₁ v₂ => simp [TensorProduct.inner_tmul, hX, hY]
    | add v₁ v₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]

private structure ParallelHilbert where
  Carrier : Type*
  [normed : NormedAddCommGroup Carrier]
  [inner : InnerProductSpace ℂ Carrier]

attribute [instance] ParallelHilbert.normed ParallelHilbert.inner

@[reducible] private def parallelHilbert (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ℕ → ParallelHilbert
  | 0 => ⟨E⟩
  | m+1 => ⟨E ⊗[ℂ] (parallelHilbert E m).Carrier⟩

/-- Tensor power with `m+1` nonempty factors. The zero index is one use. -/
abbrev ParallelPower (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (m : ℕ) : Type _ :=
  (parallelHilbert E m).Carrier

instance parallelPowerNormed (m : ℕ) : NormedAddCommGroup (ParallelPower E m) :=
  (parallelHilbert E m).normed

instance parallelPowerInner (m : ℕ) : InnerProductSpace ℂ (ParallelPower E m) :=
  (parallelHilbert E m).inner

/-- The independent parallel product of one Stinespring isometry. -/
def parallelIsometry (V : E →ₗᵢ[ℂ] F) : (m : ℕ) → ParallelPower E m →ₗᵢ[ℂ] ParallelPower F m
  | 0 => V
  | m+1 => TensorProduct.mapIsometry V (parallelIsometry V m)

/-- The product-rule tangent obtained by inserting the derivative once on
each of the distinct probe registers. -/
def parallelTangent (V : E →ₗᵢ[ℂ] F) (W : E →L[ℂ] F) :
    (m : ℕ) → ParallelPower E m →L[ℂ] ParallelPower F m
  | 0 => W
  | m+1 =>
    TensorProduct.mapL W (parallelIsometry V m).toContinuousLinearMap +
      TensorProduct.mapL V.toContinuousLinearMap (parallelTangent V W m)

private def parallelConnection (C : E →L[ℂ] E) :
    (m : ℕ) → ParallelPower E m →L[ℂ] ParallelPower E m
  | 0 => C
  | m+1 => TensorProduct.mapL C (ContinuousLinearMap.id ℂ (ParallelPower E m)) +
      TensorProduct.mapL (ContinuousLinearMap.id ℂ E) (parallelConnection C m)

private theorem norm_parallelConnection_le (C : E →L[ℂ] E) (m : ℕ) :
    ‖parallelConnection C m‖ ≤ (m+1 : ℝ) * ‖C‖ := by
  induction m with
  | zero => simp only [parallelConnection, Nat.cast_zero, zero_add, one_mul, le_refl]
  | succ m ih =>
    calc
      _ ≤ ‖TensorProduct.mapL C (ContinuousLinearMap.id ℂ (ParallelPower E m))‖ +
          ‖TensorProduct.mapL (ContinuousLinearMap.id ℂ E) (parallelConnection C m)‖ :=
        norm_add_le _ _
      _ ≤ ‖C‖ + ‖parallelConnection C m‖ := by
        apply add_le_add
        · apply (TensorProduct.norm_mapL_le _ _).trans
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℂ)
              (E := ParallelPower E m)) (norm_nonneg C)
        · apply (TensorProduct.norm_mapL_le _ _).trans
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_id_le (𝕜 := ℂ)
              (E := E)) (norm_nonneg (parallelConnection C m))
      _ ≤ _ := by push_cast; linarith

private theorem parallelTangent_inner
    (V : E →ₗᵢ[ℂ] F) (W : E →L[ℂ] F) (C D : E →L[ℂ] E)
    (hC : ∀ x y, ⟪V x, W y⟫_ℂ = ⟪x, C y⟫_ℂ)
    (hD : ∀ x y, ⟪W x, V y⟫_ℂ = ⟪x, D y⟫_ℂ) :
    ∀ m, (∀ x y, ⟪parallelIsometry V m x, parallelTangent V W m y⟫_ℂ =
      ⟪x, parallelConnection C m y⟫_ℂ) ∧
      (∀ x y, ⟪parallelTangent V W m x, parallelIsometry V m y⟫_ℂ =
      ⟪x, parallelConnection D m y⟫_ℂ) := by
  intro m
  induction m with
  | zero => exact ⟨hC, hD⟩
  | succ m ih =>
    let U := (parallelIsometry V m).toContinuousLinearMap
    let T := parallelTangent V W m
    let V' := V.toContinuousLinearMap
    have hI : ∀ x y, ⟪V' x, V' y⟫_ℂ = ⟪x, ContinuousLinearMap.id ℂ E y⟫_ℂ :=
      fun x y => V.inner_map_map x y
    have hJ : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, ContinuousLinearMap.id ℂ (ParallelPower E m) y⟫_ℂ :=
      fun x y => (parallelIsometry V m).inner_map_map x y
    have hmap (x : E ⊗[ℂ] ParallelPower E m) :
        TensorProduct.mapIsometry V (parallelIsometry V m) x = TensorProduct.mapL V' U x := by
      simp only [TensorProduct.mapIsometry_apply, TensorProduct.mapL_apply]
      rfl
    constructor
    · intro x y
      rw [parallelIsometry, parallelTangent, parallelConnection, hmap]
      change ⟪TensorProduct.mapL V' U x,
        (TensorProduct.mapL W U + TensorProduct.mapL V' T) y⟫_ℂ =
        ⟪x, (TensorProduct.mapL C (ContinuousLinearMap.id ℂ (ParallelPower E m)) +
          TensorProduct.mapL (ContinuousLinearMap.id ℂ E) (parallelConnection C m)) y⟫_ℂ
      simp only [add_apply, inner_add_right]
      rw [tensor_inner_contract _ _ _ _ _ _ hC hJ, tensor_inner_contract _ _ _ _ _ _ hI ih.1]
    · intro x y
      rw [parallelIsometry, parallelTangent, parallelConnection, hmap]
      change ⟪(TensorProduct.mapL W U + TensorProduct.mapL V' T) x,
        TensorProduct.mapL V' U y⟫_ℂ =
        ⟪x, (TensorProduct.mapL D (ContinuousLinearMap.id ℂ (ParallelPower E m)) +
          TensorProduct.mapL (ContinuousLinearMap.id ℂ E) (parallelConnection D m)) y⟫_ℂ
      simp only [add_apply, inner_add_left, inner_add_right]
      rw [tensor_inner_contract _ _ _ _ _ _ hD hJ, tensor_inner_contract _ _ _ _ _ _ hI ih.2]

private theorem tensor_apply_norm_le (A : E →L[ℂ] F) (B : G →L[ℂ] J) (u : E ⊗[ℂ] G) :
    ‖TensorProduct.mapL A B u‖ ≤ ‖A‖ * ‖B‖ * ‖u‖ :=
  ((TensorProduct.mapL A B).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (TensorProduct.norm_mapL_le _ _) (norm_nonneg _))

set_option maxHeartbeats 500000 in
private theorem tensor_quadratic_le (C : E →L[ℂ] E) (D : G →L[ℂ] G) (u : E ⊗[ℂ] G) :
    (⟪u, TensorProduct.mapL C D u⟫_ℂ).re ≤ ‖C‖ * ‖D‖ * ‖u‖^2 := by
  calc
    _ ≤ ‖⟪u, TensorProduct.mapL C D u⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖u‖ * ‖TensorProduct.mapL C D u‖ := norm_inner_le_norm (𝕜 := ℂ) u (TensorProduct.mapL C D u)
    _ ≤ ‖u‖ * (‖C‖ * ‖D‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (tensor_apply_norm_le C D u) (norm_nonneg _)
    _ = _ := by ring

private theorem sq_opNorm_le_of_apply_sq_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : X →L[ℂ] Y) (c : ℝ) (hc : 0 ≤ c) (h : ∀ x, ‖L x‖^2 ≤ c * ‖x‖^2) :
    ‖L‖^2 ≤ c := by
  have hL : ‖L‖ ≤ Real.sqrt c := L.opNorm_le_bound (Real.sqrt_nonneg _) (fun x => by
    have hs := Real.sqrt_le_sqrt (h x)
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hc] using hs)
  calc
    _ ≤ (Real.sqrt c)^2 := pow_le_pow_left₀ (norm_nonneg _) hL 2
    _ = _ := Real.sq_sqrt hc

/-- Sharp squared-norm estimate for the parallel derivative. The (m+1)
diagonal terms depend on the full tangent norm, and the (m(m+1)) off-diagonal
terms depend only on the pulled-back connection. -/
theorem parallelTangent_norm_sq_le_of_contractions
    (V : E →ₗᵢ[ℂ] F) (W : E →L[ℂ] F) (C D : E →L[ℂ] E) (b : ℝ)
    (hC : ∀ x y, ⟪V x, W y⟫_ℂ = ⟪x, C y⟫_ℂ)
    (hD : ∀ x y, ⟪W x, V y⟫_ℂ = ⟪x, D y⟫_ℂ)
    (hCB : ‖C‖ ≤ b) (hDB : ‖D‖ ≤ b) (m : ℕ) :
    ‖parallelTangent V W m‖^2 ≤ (m+1 : ℝ) * ‖W‖^2 + m * (m+1) * b^2 := by
  have hb : 0 ≤ b := (norm_nonneg C).trans hCB
  induction m with
  | zero => simp only [parallelTangent, Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero, le_refl]
  | succ m ih =>
    let U := (parallelIsometry V m).toContinuousLinearMap
    let T := parallelTangent V W m
    let V' := V.toContinuousLinearMap
    let k : ℝ := m+1
    let c : ℝ := k * ‖W‖^2 + (m : ℝ) * k * b^2
    have hT : ‖T‖^2 ≤ c := ih
    have hk : 0 ≤ k := by positivity
    have hU : ‖U‖ ≤ 1 := (parallelIsometry V m).norm_toContinuousLinearMap_le
    have hV : ‖V'‖ ≤ 1 := V.norm_toContinuousLinearMap_le
    have hpB (x : E ⊗[ℂ] ParallelPower E m) :
        ‖TensorProduct.mapL W U x‖ ≤ ‖W‖ * ‖x‖ := by
      have hp := tensor_apply_norm_le W U x
      exact hp.trans (by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hU (norm_nonneg W))
    have hqB (x : E ⊗[ℂ] ParallelPower E m) :
        ‖TensorProduct.mapL V' T x‖ ≤ ‖T‖ * ‖x‖ := by
      have hq := tensor_apply_norm_le V' T x
      exact hq.trans (by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hV (norm_nonneg T))
    have hcros (x : E ⊗[ℂ] ParallelPower E m) :
        (⟪TensorProduct.mapL W U x, TensorProduct.mapL V' T x⟫_ℂ).re ≤
          k * b^2 * ‖x‖^2 := by
      rw [tensor_inner_contract _ _ _ _ _ _ hD (parallelTangent_inner V W C D hC hD m).1]
      have hN : ‖parallelConnection C m‖ ≤ k * b :=
        (norm_parallelConnection_le C m).trans (mul_le_mul_of_nonneg_left hCB hk)
      calc
        _ ≤ ‖D‖ * ‖parallelConnection C m‖ * ‖x‖^2 := tensor_quadratic_le D _ x
        _ ≤ b * (k * b) * ‖x‖^2 := by gcongr
        _ = _ := by ring
    apply sq_opNorm_le_of_apply_sq_le _ _ (by positivity)
    intro x
    change ‖(TensorProduct.mapL W U + TensorProduct.mapL V' T) x‖^2 ≤ _
    rw [add_apply, norm_add_sq (𝕜 := ℂ)]
    have hp := pow_le_pow_left₀ (norm_nonneg _) (hpB x) 2
    have hq := pow_le_pow_left₀ (norm_nonneg _) (hqB x) 2
    rw [mul_pow] at hp hq
    have hq' := hq.trans (mul_le_mul_of_nonneg_right hT (sq_nonneg _))
    have hs := add_le_add (add_le_add hp (mul_le_mul_of_nonneg_left (hcros x)
      (by norm_num : (0:ℝ) ≤ 2))) hq'
    apply hs.trans_eq
    simp only [k, c, Nat.cast_succ]
    ring

private theorem hasDerivAt_tensor_observation
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (R : F ⊗[ℂ] J →ₗᵢ[ℂ] Z) (f : ℝ → F) (g : ℝ → J) (t : ℝ) (df : F) (dg : J)
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => R (f s ⊗ₜ[ℂ] g s))
      (R (df ⊗ₜ[ℂ] g t) + R (f t ⊗ₜ[ℂ] dg)) t := by
  have B : IsBoundedBilinearMap ℝ (fun p : F × J => R (p.1 ⊗ₜ[ℂ] p.2)) := {
    add_left x y z := by rw [TensorProduct.add_tmul, map_add]
    add_right x y z := by rw [TensorProduct.tmul_add, map_add]
    smul_left a x y := by
      change R ((a • x : F) ⊗ₜ[ℂ] y) = (a : ℂ) • R (x ⊗ₜ[ℂ] y)
      rw [← algebraMap_smul ℂ a x, ← TensorProduct.smul_tmul', map_smul]
      rfl
    smul_right a x y := by
      change R (x ⊗ₜ[ℂ] (a • y : J)) = (a : ℂ) • R (x ⊗ₜ[ℂ] y)
      rw [← algebraMap_smul ℂ a y, TensorProduct.tmul_smul, map_smul]
      rfl
    bound := ⟨1, by norm_num, fun x y => by rw [LinearIsometry.norm_map, TensorProduct.norm_tmul, one_mul]⟩ }
  have h := (B.hasFDerivAt (f t, g t)).comp_hasDerivAt t (hf.prodMk hg)
  simpa only [Function.comp_def, IsBoundedBilinearMap.deriv_apply, add_comm] using h

/-- The parallel insertion operator is the strong derivative of the actual
tensor power of the Stinespring isometries. -/
theorem parallelIsometry_hasDerivAt
    (V : ℝ → E →ₗᵢ[ℂ] F) (W : E →L[ℂ] F) (t : ℝ)
    (hV : ∀ x, HasDerivAt (fun s => V s x) (W x) t) (m : ℕ)
    (x : ParallelPower E m) :
    HasDerivAt (fun s => parallelIsometry (V s) m x) (parallelTangent (V t) W m x) t := by
  induction m with
  | zero => exact hV x
  | succ m ih =>
    change E ⊗[ℂ] ParallelPower E m at x
    induction x using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [parallelIsometry, parallelTangent, add_apply]
      let R : F ⊗[ℂ] ParallelPower F m →ₗᵢ[ℂ] ParallelPower F (m+1) :=
        LinearIsometry.id
      exact hasDerivAt_tensor_observation R _ _ t _ _ (hV u) (ih v)
    | add u v h₁ h₂ => simpa only [map_add] using h₁.fun_add h₂

section Hilbert

variable [CompleteSpace E] [CompleteSpace F]

/-- The manuscript's sharp independent-parallel bound before tracing out any
register, with `m+1` uses. -/
theorem parallelStinespring_derivative_norm_sq_le
    (V : E →ₗᵢ[ℂ] F) (W : E →L[ℂ] F) (m : ℕ) :
    ‖parallelTangent V W m‖^2 ≤
      (m+1 : ℝ) * ‖W† ∘L W‖ + m * (m+1) * ‖stinespringConnection V W‖^2 := by
  let C := V.toContinuousLinearMap† ∘L W
  let D := W† ∘L V.toContinuousLinearMap
  have hC : ∀ x y, ⟪V x, W y⟫_ℂ = ⟪x, C y⟫_ℂ :=
    fun x y => (ContinuousLinearMap.adjoint_inner_right V.toContinuousLinearMap x (W y)).symm
  have hD : ∀ x y, ⟪W x, V y⟫_ℂ = ⟪x, D y⟫_ℂ :=
    fun x y => (ContinuousLinearMap.adjoint_inner_right W x (V y)).symm
  have hDb : ‖D‖ = ‖stinespringConnection V W‖ := by
    change ‖D‖ = ‖Complex.I • D‖
    rw [norm_smul, Complex.norm_I, one_mul]
  have hCD : ‖C‖ = ‖D‖ := by
    have hEq : C† = D := by simp [C, D, ContinuousLinearMap.adjoint_comp]
    simpa only [hEq] using (ContinuousLinearMap.adjoint.norm_map C).symm
  rw [ContinuousLinearMap.norm_adjoint_comp_self, ← pow_two]
  exact parallelTangent_norm_sq_le_of_contractions V W C D _ hC hD (hCD.trans hDb).le hDb.le m

/-- The finite retained output of independent parallel uses, with any entangled
input and carried ancilla, satisfies the exact quadratic channel-extension
bound. The output rows specify the fixed retained subsystem. -/
theorem parallelStinespring_marginal_information_le
    (V : ℝ → E →ₗᵢ[ℂ] F) (W : E →L[ℂ] F) (t : ℝ)
    (hV : ∀ x, HasDerivAt (fun s => V s x) (W x) t) (m n : ℕ)
    (x : ParallelPower E m ⊗[ℂ] G) (hx : ‖x‖ = 1)
    (R : ParallelPower F m ⊗[ℂ] G →ₗᵢ[ℂ] PurificationRows (Fin n) J) :
    let ψ := fun s => R (TensorProduct.mapIsometry (parallelIsometry (V s) m)
      (LinearIsometry.id : G →ₗᵢ[ℂ] G) x)
    let ρ := fun s => InfoTheory.PaperProofs.CorrelatedQuantumMetrology.purificationMarginal
      (ψ s) (by rw [LinearIsometry.norm_map, LinearIsometry.norm_map, hx])
    ∃ A, (∀ i j, HasDerivAt (fun s => (ρ s).mat i j) (A i j) t) ∧
      (∃ L, IsSLD (ρ t).mat A L) ∧ ∀ L, IsSLD (ρ t).mat A L →
        sldInformation (ρ t).mat L ≤
          4 * ((m+1 : ℝ) * ‖W† ∘L W‖ + m * (m+1) * ‖stinespringConnection (V t) W‖^2) := by
  let ψ := fun s => R (TensorProduct.mapIsometry (parallelIsometry (V s) m)
    (LinearIsometry.id : G →ₗᵢ[ℂ] G) x)
  have hψ (s : ℝ) : ‖ψ s‖ = 1 := by
    unfold ψ
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map, hx]
  let dψ := R (TensorProduct.mapL (parallelTangent (V t) W m) (ContinuousLinearMap.id ℂ G) x)
  have hd : HasDerivAt ψ dψ t :=
    strongIsometry_tensor_control_hasDerivAt (fun s => parallelIsometry (V s) m)
      (parallelTangent (V t) W m) R t (parallelIsometry_hasDerivAt V W t hV m) x
  obtain ⟨hρ, hL, hinfo⟩ := purificationMarginal_path_information_le ψ t dψ hψ hd
  refine ⟨_, hρ, hL, fun L hL' => (hinfo L hL').trans ?_⟩
  have hnorm : ‖dψ‖ ≤ ‖parallelTangent (V t) W m‖ := by
    have hh := norm_tensor_control_le (parallelTangent (V t) W m) R x
    simpa only [dψ, hx, mul_one] using hh
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hbound := parallelStinespring_derivative_norm_sq_le (V t) W m
  linarith [sq_nonneg ‖⟪ψ t, dψ⟫_ℂ‖]

end Hilbert

end

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
