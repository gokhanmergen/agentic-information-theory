import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringProtocol
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! The retained noiseless ancilla in an adaptive circuit. In an ancilla
basis the channel acts on each probe matrix block independently. -/

open InfoTheory ContinuousLinearMap
open scoped BigOperators InnerProductSpace InnerProduct Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {ι E F G : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

private def blockLinear (T : E →L[ℂ] F) : PurificationRows ι E →ₗ[ℂ] PurificationRows ι F where
  toFun x := WithLp.toLp 2 (fun i => T (x i))
  map_add' x y := by apply PiLp.ext; intro i; exact map_add T (x i) (y i)
  map_smul' a x := by apply PiLp.ext; intro i; exact map_smul T a (x i)

private theorem norm_blockLinear_le (T : E →L[ℂ] F) (x : PurificationRows ι E) :
    ‖blockLinear T x‖ ≤ ‖T‖ * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    change ‖T (x i)‖^2 ≤ ‖T‖^2 * ‖x i‖^2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (x i)) 2

set_option maxHeartbeats 800000 in
private def blockMap (T : E →L[ℂ] F) : PurificationRows ι E →L[ℂ] PurificationRows ι F :=
  (blockLinear (ι := ι) T).mkContinuous ‖T‖ (fun x => norm_blockLinear_le T x)

@[simp] private theorem blockMap_apply (T : E →L[ℂ] F) (x : PurificationRows ι E) (i : ι) :
    blockMap T x i = T (x i) := rfl

private theorem blockMap_norm_le (T : E →L[ℂ] F) : ‖blockMap (ι := ι) T‖ ≤ ‖T‖ :=
  opNorm_le_bound _ (norm_nonneg _) (norm_blockLinear_le T)

private theorem blockMap_comp (T : F →L[ℂ] G) (U : E →L[ℂ] F) :
    blockMap (ι := ι) (T ∘L U) = blockMap T ∘L blockMap U := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  rfl

private theorem blockMap_sub (T U : E →L[ℂ] F) :
    blockMap (ι := ι) (T - U) = blockMap T - blockMap U := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  rfl

private theorem blockMap_smul (z : ℂ) (T : E →L[ℂ] F) :
    blockMap (ι := ι) (z • T) = z • blockMap T := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  rfl

private theorem blockMap_adjoint [CompleteSpace E] [CompleteSpace F] (T : E →L[ℂ] F) :
    (blockMap (ι := ι) T)† = blockMap (T†) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right (blockMap T) y x]
  simp only [PiLp.inner_apply, blockMap_apply, ContinuousLinearMap.adjoint_inner_right]

private def blockIsometry (V : E →ₗᵢ[ℂ] F) : PurificationRows ι E →ₗᵢ[ℂ] PurificationRows ι F where
  toLinearMap := blockLinear V.toContinuousLinearMap
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun r : ℝ => r ^ 2) (V.norm_map (x i))

private theorem blockIsometry_hasDerivAt
    (V : ℝ → E →ₗᵢ[ℂ] F) (W : E →L[ℂ] F) (t : ℝ)
    (hV : ∀ x, HasDerivAt (fun s => V s x) (W x) t) (u : PurificationRows ι E) :
    HasDerivAt (fun s => blockIsometry (V s) u) (blockMap W u) t := by
  let C := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => F)).symm.toContinuousLinearMap
  have hd : HasDerivAt (fun s i => V s (u i)) (fun i => W (u i)) t :=
    hasDerivAt_pi.2 (fun i => hV (u i))
  exact C.hasFDerivAt.comp_hasDerivAt t hd

variable {a d : ℕ}
  {N : Type} [NormedAddCommGroup N] [InnerProductSpace ℂ N]

/-- The ordinary compound basis, with the ancilla index first. -/
def stinespringBlockIndex (r : Fin a) (i : Fin d) : Fin (a*d) :=
  finProdFinEquiv (r, i)

private def blockCurry (N : Type*) [NormedAddCommGroup N] [InnerProductSpace ℂ N] :
    PurificationRows (Fin (a*d)) N ≃ₗᵢ[ℂ]
      PurificationRows (Fin a) (PurificationRows (Fin d) N) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ N
    (((Equiv.sigmaEquivProd (Fin a) (Fin d)).trans finProdFinEquiv).symm)).trans
      (LinearIsometryEquiv.piLpCurry ℂ 2 (fun (_ : Fin a) (_ : Fin d) => N))

@[simp] private theorem blockCurry_apply (N : Type*) [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    (x : PurificationRows (Fin (a*d)) N) (r : Fin a) (i : Fin d) :
    blockCurry N x r i = x (stinespringBlockIndex r i) := rfl

@[simp] private theorem blockCurry_symm_apply (N : Type*) [NormedAddCommGroup N]
    [InnerProductSpace ℂ N] (x : PurificationRows (Fin a) (PurificationRows (Fin d) N))
    (r : Fin a) (i : Fin d) :
    (blockCurry N).symm x (stinespringBlockIndex r i) = x r i := by
  exact congrArg (fun u : PurificationRows (Fin a) (PurificationRows (Fin d) N) => u r i)
    ((blockCurry N).apply_symm_apply x)

local notation "Probe[" d "]" => EuclideanSpace ℂ (Fin d)
local notation "Output[" d ", " N "]" => PurificationRows (Fin d) N

/-- Extend the probe isometry by the identity on the retained ancilla. -/
def stinespringAncillaIsometry (a : ℕ) (V : Probe[d] →ₗᵢ[ℂ] Output[d, N]) :
    Probe[a*d] →ₗᵢ[ℂ] Output[a*d, N] :=
  (blockCurry N).symm.toLinearIsometry.comp
    ((blockIsometry V).comp (blockCurry ℂ).toLinearIsometry)

private def ancillaMap {N₁ N₂ : Type*}
    [NormedAddCommGroup N₁] [InnerProductSpace ℂ N₁]
    [NormedAddCommGroup N₂] [InnerProductSpace ℂ N₂]
    (T : Output[d, N₁] →L[ℂ] Output[d, N₂]) :
    Output[a*d, N₁] →L[ℂ] Output[a*d, N₂] :=
  (blockCurry N₂).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (blockMap T ∘L (blockCurry N₁).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem stinespringAncillaIsometry_toContinuousLinearMap
    (V : Probe[d] →ₗᵢ[ℂ] Output[d, N]) :
    (stinespringAncillaIsometry a V).toContinuousLinearMap = ancillaMap V.toContinuousLinearMap := rfl

private theorem ancillaMap_norm_le {N₁ N₂ : Type*}
    [NormedAddCommGroup N₁] [InnerProductSpace ℂ N₁]
    [NormedAddCommGroup N₂] [InnerProductSpace ℂ N₂] (T : Output[d, N₁] →L[ℂ] Output[d, N₂]) :
    ‖ancillaMap (a := a) T‖ ≤ ‖T‖ := by
  unfold ancillaMap
  rw [opNorm_linearIsometryEquiv_comp, opNorm_comp_linearIsometryEquiv]
  exact blockMap_norm_le T

private theorem ancillaMap_apply {N₁ N₂ : Type*}
    [NormedAddCommGroup N₁] [InnerProductSpace ℂ N₁]
    [NormedAddCommGroup N₂] [InnerProductSpace ℂ N₂]
    (T : Output[d, N₁] →L[ℂ] Output[d, N₂]) (x : Output[a*d, N₁])
    (r : Fin a) (i : Fin d) :
    ancillaMap T x (stinespringBlockIndex r i) = T (blockCurry N₁ x r) i := by
  simp [ancillaMap]

private theorem stinespringAncilla_hasDerivAt
    (V : ℝ → Probe[d] →ₗᵢ[ℂ] Output[d, N]) (W : Probe[d] →L[ℂ] Output[d, N]) (t : ℝ)
    (hV : ∀ x, HasDerivAt (fun s => V s x) (W x) t) (u : Probe[a*d]) :
    HasDerivAt (fun s => stinespringAncillaIsometry a (V s) u) (ancillaMap W u) t := by
  let R := (blockCurry N (a := a) (d := d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (blockIsometry_hasDerivAt V W t hV (blockCurry ℂ u))

private theorem blockCurry_ancillaMap_apply {N₁ N₂ : Type*}
    [NormedAddCommGroup N₁] [InnerProductSpace ℂ N₁]
    [NormedAddCommGroup N₂] [InnerProductSpace ℂ N₂]
    (T : Output[d, N₁] →L[ℂ] Output[d, N₂]) (x : Output[a*d, N₁]) :
    blockCurry N₂ (ancillaMap T x) = blockMap T (blockCurry N₁ x) := by
  unfold ancillaMap
  exact (blockCurry N₂).apply_symm_apply _

private theorem ancillaMap_adjoint {N₁ N₂ : Type*}
    [NormedAddCommGroup N₁] [InnerProductSpace ℂ N₁] [CompleteSpace N₁]
    [NormedAddCommGroup N₂] [InnerProductSpace ℂ N₂] [CompleteSpace N₂]
    (T : Output[d, N₁] →L[ℂ] Output[d, N₂]) :
    (ancillaMap (a := a) T)† = ancillaMap (T†) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right (ancillaMap T) y x]
  calc
    _ = ⟪blockCurry N₂ (ancillaMap T y), blockCurry N₂ x⟫_ℂ :=
      ((blockCurry N₂).inner_map_map _ _).symm
    _ = ⟪blockCurry N₁ y, blockCurry N₁ (ancillaMap (T†) x)⟫_ℂ := by
      rw [blockCurry_ancillaMap_apply, blockCurry_ancillaMap_apply, ← blockMap_adjoint]
      exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = _ := (blockCurry N₁).inner_map_map _ _

private theorem ancillaMap_comp {N₁ N₂ N₃ : Type*}
    [NormedAddCommGroup N₁] [InnerProductSpace ℂ N₁]
    [NormedAddCommGroup N₂] [InnerProductSpace ℂ N₂]
    [NormedAddCommGroup N₃] [InnerProductSpace ℂ N₃]
    (T : Output[d, N₂] →L[ℂ] Output[d, N₃]) (U : Output[d, N₁] →L[ℂ] Output[d, N₂]) :
    ancillaMap (a := a) (T ∘L U) = ancillaMap T ∘L ancillaMap U := by
  apply ContinuousLinearMap.ext
  intro x
  apply (blockCurry N₃).injective
  simp only [comp_apply, blockCurry_ancillaMap_apply, blockMap_comp]

private theorem ancillaMap_sub {N₁ N₂ : Type*}
    [NormedAddCommGroup N₁] [InnerProductSpace ℂ N₁]
    [NormedAddCommGroup N₂] [InnerProductSpace ℂ N₂]
    (T U : Output[d, N₁] →L[ℂ] Output[d, N₂]) :
    ancillaMap (a := a) (T - U) = ancillaMap T - ancillaMap U := by
  apply ContinuousLinearMap.ext
  intro x
  apply (blockCurry N₂).injective
  simp only [sub_apply, map_sub, blockCurry_ancillaMap_apply, blockMap_sub]

private theorem ancillaMap_smul {N₁ N₂ : Type*}
    [NormedAddCommGroup N₁] [InnerProductSpace ℂ N₁]
    [NormedAddCommGroup N₂] [InnerProductSpace ℂ N₂]
    (z : ℂ) (T : Output[d, N₁] →L[ℂ] Output[d, N₂]) :
    ancillaMap (a := a) (z • T) = z • ancillaMap T := by
  apply ContinuousLinearMap.ext
  intro x
  apply (blockCurry N₂).injective
  simp only [smul_apply, map_smul, blockCurry_ancillaMap_apply, blockMap_smul]

private theorem stinespringAncillaConnection [CompleteSpace N]
    (V : Probe[d] →ₗᵢ[ℂ] Output[d, N]) (W : Probe[d] →L[ℂ] Output[d, N]) :
    stinespringConnection (stinespringAncillaIsometry a V) (ancillaMap W) =
      ancillaMap (stinespringConnection V W) := by
  simp only [stinespringConnection, stinespringAncillaIsometry_toContinuousLinearMap,
    ancillaMap_adjoint, ancillaMap_comp, ancillaMap_smul]

private theorem stinespringAncillaGramDifference [CompleteSpace N]
    (V : Probe[d] →ₗᵢ[ℂ] Output[d, N]) (W : Probe[d] →L[ℂ] Output[d, N]) :
    stinespringGramDifference (stinespringAncillaIsometry a V) (ancillaMap W) =
      ancillaMap (stinespringGramDifference V W) := by
  simp only [stinespringGramDifference, stinespringAncillaConnection,
    ancillaMap_adjoint, ancillaMap_comp, ancillaMap_sub]

/-- The original probe channel acts on each pair of retained ancilla basis
indices by the same linear matrix map, including off-diagonal blocks. -/
def stinespringChannelWithAncilla (V : Probe[d] →ₗᵢ[ℂ] Output[d, N])
    (ρ : Matrix (Fin (a*d)) (Fin (a*d)) ℂ) : Matrix (Fin (a*d)) (Fin (a*d)) ℂ :=
  Matrix.of fun x y =>
    let (r, i) := (finProdFinEquiv (m := a) (n := d)).symm x
    let (s, j) := (finProdFinEquiv (m := a) (n := d)).symm y
    stinespringMarginalMap V (Matrix.of fun k l =>
      ρ (stinespringBlockIndex r k) (stinespringBlockIndex s l)) i j

private theorem stinespringAncilla_basis (V : Probe[d] →ₗᵢ[ℂ] Output[d, N])
    (r s : Fin a) (i k : Fin d) :
    stinespringAncillaIsometry a V (EuclideanSpace.single (stinespringBlockIndex r k) (1 : ℂ))
      (stinespringBlockIndex s i) = if r = s then V (EuclideanSpace.single k (1 : ℂ)) i else 0 := by
  classical
  change ancillaMap V.toContinuousLinearMap _ _ = _
  rw [ancillaMap_apply]
  by_cases h : r = s
  · subst s
    rw [if_pos rfl]
    have he : blockCurry ℂ (EuclideanSpace.single (stinespringBlockIndex r k) (1 : ℂ)) r =
        EuclideanSpace.single k 1 := by
      apply PiLp.ext
      intro l
      simp [PiLp.single_apply, stinespringBlockIndex]
    rw [he]
    rfl
  · rw [if_neg h]
    have hzero :
        blockCurry ℂ (EuclideanSpace.single (stinespringBlockIndex r k) (1 : ℂ)) s = 0 := by
      apply PiLp.ext
      intro l
      simp [PiLp.single_apply, stinespringBlockIndex, h, Ne.symm h]
    rw [hzero, map_zero]
    rfl

set_option maxHeartbeats 500000 in
/-- The physical marginal of the extended isometry is exactly the probe
channel tensored with the identity on the retained finite ancilla. -/
theorem stinespringAncilla_marginalMap (V : Probe[d] →ₗᵢ[ℂ] Output[d, N])
    (ρ : Matrix (Fin (a*d)) (Fin (a*d)) ℂ) :
    stinespringMarginalMap (stinespringAncillaIsometry a V) ρ =
      stinespringChannelWithAncilla V ρ := by
  classical
  let e : Fin a × Fin d ≃ Fin (a*d) := finProdFinEquiv
  ext x y
  obtain ⟨⟨r, i⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨s, j⟩, rfl⟩ := e.surjective y
  simp only [stinespringMarginalMap, stinespringChannelWithAncilla, Matrix.of_apply, e,
    Equiv.symm_apply_apply]
  change (∑ u, ∑ v, ρ u v *
    ⟪stinespringAncillaIsometry a V (EuclideanSpace.single v (1 : ℂ)) (e (s,j)),
     stinespringAncillaIsometry a V (EuclideanSpace.single u (1 : ℂ)) (e (r,i))⟫_ℂ) =
    ∑ k, ∑ l, ρ (e (r,k)) (e (s,l)) *
      ⟪V (EuclideanSpace.single l (1 : ℂ)) j, V (EuclideanSpace.single k (1 : ℂ)) i⟫_ℂ
  calc
    _ = ∑ u : Fin a × Fin d, ∑ v : Fin a × Fin d, ρ (e u) (e v) *
        ⟪stinespringAncillaIsometry a V (EuclideanSpace.single (e v) (1 : ℂ)) (e (s,j)),
         stinespringAncillaIsometry a V (EuclideanSpace.single (e u) (1 : ℂ)) (e (r,i))⟫_ℂ := by
      rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      intro u _
      exact (e.sum_comp _).symm
    _ = _ := by
      have hrow (u v : Fin a) (k l : Fin d) :
          stinespringAncillaIsometry a V (EuclideanSpace.single (e (u,k)) (1 : ℂ)) (e (v,l)) =
            if u = v then V (EuclideanSpace.single k (1 : ℂ)) l else 0 :=
        stinespringAncilla_basis V u v l k
      simp only [Fintype.sum_prod_type, hrow]
      rw [Finset.sum_eq_single r]
      · simp only [if_pos]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_eq_single s]
        · simp
        · intro v _ hv
          simp [hv]
        · simp
      · intro u _ hu
        simp [if_neg hu]
      · simp

/-- An adaptive protocol on probe and retained ancilla, with arbitrary
parameter-independent controls on their joint system. -/
def stinespringAncillaProtocolOutput (V : Probe[d] →ₗᵢ[ℂ] Output[d, N])
    (C : ℕ → QuantumChannel (a*d) (a*d)) (ρ : DensityMatrix (a*d)) :
    ℕ → Matrix (Fin (a*d)) (Fin (a*d)) ℂ
  | 0 => ρ.mat
  | m+1 => (C m).applyMat (stinespringChannelWithAncilla V (stinespringAncillaProtocolOutput V C ρ m))

private theorem stinespringAncillaProtocolOutput_eq (V : Probe[d] →ₗᵢ[ℂ] Output[d, N])
    (C : ℕ → QuantumChannel (a*d) (a*d)) (ρ : DensityMatrix (a*d)) (m : ℕ) :
    stinespringProtocolOutput (stinespringAncillaIsometry a V) C ρ m =
      stinespringAncillaProtocolOutput V C ρ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [stinespringProtocolOutput, stinespringAncillaProtocolOutput,
      stinespringAncilla_marginalMap, ih]

/-- The physical finite adaptive bound with arbitrary mixed input on probe
and retained noiseless ancilla, using the unextended probe operator norms. -/
theorem stinespringAncillaProtocolOutput_information_le [CompleteSpace N]
    (V : ℝ → Probe[d] →ₗᵢ[ℂ] Output[d, N]) (W : Probe[d] →L[ℂ] Output[d, N]) (ω : ℝ)
    (hV : ∀ x, HasDerivAt (fun t => V t x) (W x) ω)
    (C : ℕ → QuantumChannel (a*d) (a*d)) (ρ : DensityMatrix (a*d)) (m : ℕ) :
    let output := fun t => stinespringAncillaProtocolOutput (V t) C ρ m
    ∃ A, (∀ i j, HasDerivAt (fun t => output t i j) (A i j) ω) ∧
      (∃ L, IsSLD (output ω) A L) ∧
      ∀ L, IsSLD (output ω) A L → sldInformation (output ω) L ≤
        4 * (Real.sqrt (m * ‖stinespringGramDifference (V ω) W‖) +
          m * ‖stinespringConnection (V ω) W‖)^2 := by
  obtain ⟨A, hA, hL, hb⟩ := stinespringProtocolOutput_information_le
    (fun t => stinespringAncillaIsometry a (V t)) (ancillaMap W) ω
    (stinespringAncilla_hasDerivAt V W ω hV) C ρ m
  simp only [stinespringAncillaProtocolOutput_eq] at hA hL hb
  refine ⟨A, hA, hL, fun L hSLD => (hb L hSLD).trans ?_⟩
  rw [stinespringAncillaGramDifference, stinespringAncillaConnection]
  gcongr <;> apply ancillaMap_norm_le

/-- The exact one-use physical marginal bound with an arbitrary mixed
state on the probe and noiseless ancilla. -/
theorem stinespringChannelWithAncilla_information_le
    (V : ℝ → Probe[d] →ₗᵢ[ℂ] Output[d, N]) (W : Probe[d] →L[ℂ] Output[d, N]) (ω : ℝ)
    (hV : ∀ x, HasDerivAt (fun t => V t x) (W x) ω) (ρ : DensityMatrix (a*d)) :
    let output := fun t => stinespringChannelWithAncilla (V t) ρ.mat
    ∃ A, (∀ i j, HasDerivAt (fun t => output t i j) (A i j) ω) ∧
      (∃ L, IsSLD (output ω) A L) ∧
      ∀ L, IsSLD (output ω) A L → sldInformation (output ω) L ≤ 4 * ‖W‖^2 := by
  obtain ⟨A, hA, hL, hb⟩ := stinespringMarginalMap_information_le
    (fun t => stinespringAncillaIsometry a (V t)) (ancillaMap W) ω
    (stinespringAncilla_hasDerivAt V W ω hV) ρ
  simp only [stinespringAncilla_marginalMap] at hA hL hb
  refine ⟨A, hA, hL, fun L hSLD => (hb L hSLD).trans ?_⟩
  gcongr
  exact ancillaMap_norm_le W

private def identityFiniteControl (n : ℕ) : QuantumChannel n n where
  numKraus := 1
  kraus := fun _ => 1
  tracePreserving := by simp

private theorem identityFiniteControl_apply (n : ℕ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    (identityFiniteControl n).applyMat ρ = ρ := by
  change (∑ _ : Fin 1, (1 : Matrix (Fin n) (Fin n) ℂ) * ρ * (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ) = ρ
  rw [Fin.sum_univ_one, Matrix.conjTranspose_one, one_mul, mul_one]

private def extendFiniteControls {m n : ℕ} (C : Fin m → QuantumChannel n n) (k : ℕ) :
    QuantumChannel n n :=
  if h : k < m then C ⟨k,h⟩ else identityFiniteControl n

/-- Actual adaptive output for m+1 probe interactions and exactly m
intermediate controls. The last interaction has no following control. -/
def stinespringMUseAdaptive (V : Probe[d] →ₗᵢ[ℂ] Output[d, N]) (m : ℕ)
    (C : Fin m → QuantumChannel (a*d) (a*d)) (ρ : DensityMatrix (a*d)) :
    Matrix (Fin (a*d)) (Fin (a*d)) ℂ :=
  stinespringChannelWithAncilla V (stinespringAncillaProtocolOutput V (extendFiniteControls C) ρ m)

private theorem stinespringAncillaProtocolOutput_succ_eq
    (V : Probe[d] →ₗᵢ[ℂ] Output[d, N]) (m : ℕ)
    (C : Fin m → QuantumChannel (a*d) (a*d)) (ρ : DensityMatrix (a*d)) :
    stinespringAncillaProtocolOutput V (extendFiniteControls C) ρ (m+1) =
      stinespringMUseAdaptive V m C ρ := by
  rw [stinespringAncillaProtocolOutput, extendFiniteControls, dif_neg (Nat.lt_irrefl m),
    identityFiniteControl_apply]
  rfl

/-- The adaptive half of the manuscript's Stinespring lemma. The m+1
interactions can be interleaved by arbitrary fixed CPTP controls. -/
theorem stinespringMUseAdaptive_information_le [CompleteSpace N]
    (V : ℝ → Probe[d] →ₗᵢ[ℂ] Output[d, N]) (W : Probe[d] →L[ℂ] Output[d, N]) (ω : ℝ)
    (hV : ∀ x, HasDerivAt (fun t => V t x) (W x) ω) (m : ℕ)
    (C : Fin m → QuantumChannel (a*d) (a*d)) (ρ : DensityMatrix (a*d)) :
    let output := fun t => stinespringMUseAdaptive (V t) m C ρ
    ∃ A, (∀ i j, HasDerivAt (fun t => output t i j) (A i j) ω) ∧
      (∃ L, IsSLD (output ω) A L) ∧
      ∀ L, IsSLD (output ω) A L → sldInformation (output ω) L ≤
        4 * (Real.sqrt ((m+1 : ℝ) * ‖stinespringGramDifference (V ω) W‖) +
          (m+1 : ℝ) * ‖stinespringConnection (V ω) W‖)^2 := by
  simpa only [stinespringAncillaProtocolOutput_succ_eq, Nat.cast_succ] using
    stinespringAncillaProtocolOutput_information_le V W ω hV (extendFiniteControls C) ρ (m+1)

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
