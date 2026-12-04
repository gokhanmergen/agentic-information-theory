import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringRows
import Mathlib.Analysis.InnerProductSpace.Completion

/-! A finite adaptive protocol built from the physical marginal of a Stinespring
step and interleaved finite CPTP controls. The environment can be infinite
dimensional and grows by a completed tensor product at each use. -/

open InfoTheory ContinuousLinearMap
open scoped BigOperators InnerProductSpace InnerProduct Matrix TensorProduct

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {d : ℕ} {E : Type} {G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- The linear action of the channel obtained by tracing the given Stinespring
isometry over its environment. Matrix coefficients first expand in the
orthonormal basis of the finite probe. -/
def stinespringMarginalMap
    (V : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PurificationRows (Fin d) E)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => ∑ i, ∑ j, ρ i j *
    ⟪V (EuclideanSpace.single j (1 : ℂ)) b, V (EuclideanSpace.single i (1 : ℂ)) a⟫_ℂ

private def appendEnvironment :
    PurificationRows (Fin d) E ⊗[ℂ] G →ₗᵢ[ℂ]
      PurificationRows (Fin d) (UniformSpace.Completion (E ⊗[ℂ] G)) :=
  tensorRowsIsometry.comp
    ((TensorProduct.mapIsometry (LinearIsometry.id : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] _)
      (UniformSpace.Completion.toComplₗᵢ : (E ⊗[ℂ] G) →ₗᵢ[ℂ] _)).comp
        ((TensorProduct.assocIsometry ℂ (EuclideanSpace ℂ (Fin d)) E G).toLinearIsometry.comp
          ((tensorRowsEquiv (ι := Fin d) (E := E)).symm.toLinearIsometry.rTensor G)))

/-- Appending a fresh noise environment to a carried environment, with the
finite physical output unchanged. -/
def stinespringLift
    (V : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PurificationRows (Fin d) E) :
    PurificationRows (Fin d) G →ₗᵢ[ℂ]
      PurificationRows (Fin d) (UniformSpace.Completion (E ⊗[ℂ] G)) :=
  appendEnvironment.comp ((TensorProduct.mapIsometry V (LinearIsometry.id : G →ₗᵢ[ℂ] G)).comp
    (tensorRowsEquiv (ι := Fin d) (E := G)).symm.toLinearIsometry)

private def stinespringLiftTangent
    (W : EuclideanSpace ℂ (Fin d) →L[ℂ] PurificationRows (Fin d) E) :
    PurificationRows (Fin d) G →L[ℂ]
      PurificationRows (Fin d) (UniformSpace.Completion (E ⊗[ℂ] G)) :=
  appendEnvironment.toContinuousLinearMap ∘L
    (TensorProduct.mapL W (ContinuousLinearMap.id ℂ G)) ∘L
    (tensorRowsEquiv (ι := Fin d) (E := G)).symm.toLinearIsometry.toContinuousLinearMap

private theorem tensorRowsEquiv_symm_expansion (u : PurificationRows (Fin d) G) :
    tensorRowsEquiv.symm u = ∑ j, EuclideanSpace.single j (1 : ℂ) ⊗ₜ[ℂ] u j := by
  apply (tensorRowsEquiv (ι := Fin d) (E := G)).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_sum]
  ext i
  change u i = (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Fin d => G) i) (∑ j,
    tensorRowsEquiv (EuclideanSpace.single j (1 : ℂ) ⊗ₜ[ℂ] u j))
  rw [map_sum]
  simp [tensorRowsEquiv, PiLp.single_apply]

private theorem appendEnvironment_tmul (u : PurificationRows (Fin d) E) (v : G) (i : Fin d) :
    ((appendEnvironment (d := d) (E := E) (G := G)) (u ⊗ₜ[ℂ] v)) i = ((u i ⊗ₜ[ℂ] v : E ⊗[ℂ] G) :
      UniformSpace.Completion (E ⊗[ℂ] G)) := by
  let C := TensorProduct.mapIsometry
    (LinearIsometry.id : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d))
    (UniformSpace.Completion.toComplₗᵢ : E ⊗[ℂ] G →ₗᵢ[ℂ] _)
  let A := TensorProduct.assocIsometry ℂ (EuclideanSpace ℂ (Fin d)) E G
  have hh (x : EuclideanSpace ℂ (Fin d) ⊗[ℂ] E) :
      (tensorRowsIsometry (C (A (x ⊗ₜ[ℂ] v)))) i =
        ((tensorRowsIsometry x i ⊗ₜ[ℂ] v : E ⊗[ℂ] G) :
          UniformSpace.Completion (E ⊗[ℂ] G)) := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change tensorRowsIsometry (C (TensorProduct.assoc ℂ _ _ _ ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] v))) i = _
      rw [TensorProduct.assoc_tmul]
      change tensorRowsIsometry (a ⊗ₜ[ℂ] ((b ⊗ₜ[ℂ] v : E ⊗[ℂ] G) :
        UniformSpace.Completion (E ⊗[ℂ] G))) i = _
      rw [tensorRowsIsometry_tmul, tensorRowsIsometry_tmul, ← UniformSpace.Completion.coe_smul]
      exact congrArg (fun z : E ⊗[ℂ] G =>
        (z : UniformSpace.Completion (E ⊗[ℂ] G))) (TensorProduct.smul_tmul' _ _ _).symm
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add, PiLp.add_apply,
        UniformSpace.Completion.coe_add, hx, hy]
  change tensorRowsIsometry (C (A ((((tensorRowsEquiv (ι := Fin d) (E := E)).symm) u) ⊗ₜ[ℂ] v))) i = _
  rw [hh]
  have hu : tensorRowsIsometry (tensorRowsEquiv.symm u) = u :=
    tensorRowsEquiv.apply_symm_apply u
  rw [hu]

private theorem stinespringLift_rows
    (V : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PurificationRows (Fin d) E)
    (u : PurificationRows (Fin d) G) (i : Fin d) :
    (stinespringLift V u) i = ∑ j, ((V (EuclideanSpace.single j (1 : ℂ)) i ⊗ₜ[ℂ] u j : E ⊗[ℂ] G) :
      UniformSpace.Completion (E ⊗[ℂ] G)) := by
  change (PiLp.projₗ (𝕜 := ℂ) 2 _ i) (stinespringLift V u) = _
  change (PiLp.projₗ (𝕜 := ℂ) 2 _ i) ((appendEnvironment (d := d) (E := E) (G := G))
    (TensorProduct.mapIsometry V (LinearIsometry.id : G →ₗᵢ[ℂ] G)
      (tensorRowsEquiv.symm u))) = _
  rw [tensorRowsEquiv_symm_expansion]
  simp only [map_sum, TensorProduct.mapIsometry_apply, TensorProduct.map_tmul,
    LinearIsometry.coe_toLinearMap, LinearIsometry.id_apply, PiLp.projₗ_apply, appendEnvironment_tmul]

/-- The marginal of a lifted use is exactly the same physical channel on the
retained system, regardless of the carried environment. -/
theorem stinespringLift_cross
    (V : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PurificationRows (Fin d) E)
    (u v : PurificationRows (Fin d) G) :
    purificationCross (stinespringLift V u) (stinespringLift V v) =
      stinespringMarginalMap V (purificationCross u v) := by
  ext i j
  simp only [purificationCross, stinespringMarginalMap, Matrix.of_apply, stinespringLift_rows,
    sum_inner, inner_sum, UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]
  congr 1
  funext a
  congr 1
  funext b
  ring

private theorem stinespringLiftTangent_hasDerivAt
    (V : ℝ → EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PurificationRows (Fin d) E)
    (W : EuclideanSpace ℂ (Fin d) →L[ℂ] PurificationRows (Fin d) E) (ω : ℝ)
    (hV : ∀ v, HasDerivAt (fun t => V t v) (W v) ω) (u : PurificationRows (Fin d) G) :
    HasDerivAt (fun t => stinespringLift (V t) u) (stinespringLiftTangent W u) ω :=
  strongIsometry_tensor_control_hasDerivAt V W appendEnvironment ω hV
    (tensorRowsEquiv.symm u)

private theorem stinespringLiftTangent_norm_le
    (W : EuclideanSpace ℂ (Fin d) →L[ℂ] PurificationRows (Fin d) E)
    (u : PurificationRows (Fin d) G) :
    ‖stinespringLiftTangent W u‖ ≤ ‖W‖ * ‖u‖ := by
  have h := norm_tensor_control_le W (appendEnvironment (d := d) (E := E) (G := G))
    (tensorRowsEquiv.symm u)
  change ‖(appendEnvironment (d := d) (E := E) (G := G)) (TensorProduct.mapL W (ContinuousLinearMap.id ℂ G)
    (tensorRowsEquiv.symm u))‖ ≤ _
  rwa [LinearIsometryEquiv.norm_map] at h

private theorem stinespringLift_orthogonal
    (V : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PurificationRows (Fin d) E)
    (A : EuclideanSpace ℂ (Fin d) →L[ℂ] PurificationRows (Fin d) E)
    (hA : ∀ x y, ⟪V x, A y⟫_ℂ = 0) (u v : PurificationRows (Fin d) G) :
    ⟪stinespringLift V u, stinespringLiftTangent A v⟫_ℂ = 0 :=
  tensor_control_inner_perp V A appendEnvironment hA (tensorRowsEquiv.symm u)
    (tensorRowsEquiv.symm v)

private structure ProtocolEnvironment where
  type : Type
  [normed : NormedAddCommGroup type]
  [inner : InnerProductSpace ℂ type]

attribute [instance] ProtocolEnvironment.normed ProtocolEnvironment.inner

@[reducible] private def protocolEnvironment (N : ℕ → QuantumChannel d d) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] : ℕ → ProtocolEnvironment
  | 0 => ⟨EuclideanSpace ℂ (Fin d)⟩
  | m+1 => ⟨PurificationRows (Fin (N m).numKraus)
      (UniformSpace.Completion (E ⊗[ℂ] (protocolEnvironment N E m).type))⟩

private abbrev protocolRows (N : ℕ → QuantumChannel d d) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (m : ℕ) :=
  PurificationRows (Fin d) (protocolEnvironment N E m).type

private def protocolIsometry
    (V : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PurificationRows (Fin d) E)
    (N : ℕ → QuantumChannel d d) (m : ℕ) : protocolRows N E m →ₗᵢ[ℂ] protocolRows N E (m+1) :=
  (krausPurificationIsometry (N m)).comp (stinespringLift V)

private def protocolDerivative
    (W : EuclideanSpace ℂ (Fin d) →L[ℂ] PurificationRows (Fin d) E)
    (N : ℕ → QuantumChannel d d) (m : ℕ) : protocolRows N E m →L[ℂ] protocolRows N E (m+1) :=
  (krausPurificationIsometry (N m)).toContinuousLinearMap ∘L stinespringLiftTangent W

/-- The actual finite matrix output of a sequence of noise uses followed by
fixed CPTP controls. An identity final control gives the original interleaving
with no final control. -/
def stinespringProtocolOutput
    (V : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PurificationRows (Fin d) E) (N : ℕ → QuantumChannel d d)
    (ρ : DensityMatrix d) : ℕ → Matrix (Fin d) (Fin d) ℂ
  | 0 => ρ.mat
  | m+1 => (N m).applyMat (stinespringMarginalMap V (stinespringProtocolOutput V N ρ m))

/-- Tracing the entire isometric protocol gives the same finite matrix
as composing the physical channel with the stated controls. -/
theorem stinespringProtocolOutput_purifies
    (V : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PurificationRows (Fin d) E) (N : ℕ → QuantumChannel d d)
    (ρ : DensityMatrix d) (m : ℕ) :
    let ψ := isometricProtocolState (protocolIsometry V N) (squareRootPurification ρ) m
    purificationCross ψ ψ = stinespringProtocolOutput V N ρ m := by
  induction m with
  | zero => exact squareRootPurification_cross ρ
  | succ m ih =>
    simp only [isometricProtocolState, protocolIsometry, stinespringProtocolOutput]
    refine (krausPurification_cross _ _ _).trans ?_
    let x := isometricProtocolState (protocolIsometry V N) (squareRootPurification ρ) m
    change (N m).applyMat (purificationCross (stinespringLift V x) (stinespringLift V x)) = _
    rw [stinespringLift_cross]
    exact congrArg (fun A => (N m).applyMat (stinespringMarginalMap V A)) ih

section Complete
variable [CompleteSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Finite-output SLD information bound for the physical adaptive circuit
with arbitrary initial density matrix and any fixed finite CPTP controls. -/
theorem stinespringProtocolOutput_information_le
    (V : ℝ → EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PurificationRows (Fin d) E)
    (W : EuclideanSpace ℂ (Fin d) →L[ℂ] PurificationRows (Fin d) E) (ω : ℝ)
    (hV : ∀ v, HasDerivAt (fun t => V t v) (W v) ω)
    (N : ℕ → QuantumChannel d d) (ρ : DensityMatrix d) (m : ℕ) :
    let output := fun t => stinespringProtocolOutput (V t) N ρ m
    ∃ A, (∀ i j, HasDerivAt (fun t => output t i j) (A i j) ω) ∧
      (∃ L, IsSLD (output ω) A L) ∧
      ∀ L, IsSLD (output ω) A L → sldInformation (output ω) L ≤
        4 * (Real.sqrt (m * ‖stinespringGramDifference (V ω) W‖) +
          m * ‖stinespringConnection (V ω) W‖)^2 := by
  let B := (V ω).toContinuousLinearMap ∘L (Complex.I • stinespringConnection (V ω) W)
  let A := W - B
  have hWB : W = A + B := by dsimp [A]; abel
  have hi (t : ℝ) := (V t).adjoint_comp_self
  have ht := stinespring_tangent_skew (fun t => (V t).toContinuousLinearMap) W ω hi hV
  have hs := stinespring_tangent_split (V ω).toContinuousLinearMap W (hi ω) ht
  have horth : ∀ x y, ⟪V ω x, A y⟫_ℂ = 0 := by
    intro x y
    change ⟪(V ω).toContinuousLinearMap x, A y⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right (V ω).toContinuousLinearMap]
    change ⟪x, ((V ω).toContinuousLinearMap† ∘L A) y⟫_ℂ = 0
    have he : (V ω).toContinuousLinearMap† ∘L A = 0 := hs.2.2.1
    rw [he]
    simp
  have hAsq : ‖A‖^2 = ‖stinespringGramDifference (V ω) W‖ := by
    rw [pow_two, ← ContinuousLinearMap.norm_adjoint_comp_self A]
    exact congrArg norm hs.2.2.2.1
  have hB : ‖B‖ ≤ ‖stinespringConnection (V ω) W‖ := by
    refine B.opNorm_le_bound (norm_nonneg _) fun x => ?_
    change ‖V ω (Complex.I • stinespringConnection (V ω) W x)‖ ≤ _
    rw [LinearIsometry.norm_map, norm_smul, Complex.norm_I, one_mul]
    exact (stinespringConnection (V ω) W).le_opNorm x
  let v := fun t => protocolIsometry (V t) N
  let ψ := fun t => isometricProtocolState (v t) (squareRootPurification ρ) m
  let dψ := isometricProtocolInsertions (v ω) (protocolDerivative W N)
    (squareRootPurification ρ) m
  have hderiv (k : ℕ) (x : protocolRows N E k) :
      HasDerivAt (fun t => v t k x) (protocolDerivative W N k x) ω := by
    let C := krausPurificationIsometry (E := UniformSpace.Completion (E ⊗[ℂ]
      (protocolEnvironment N E k).type)) (N k)
    have hc y : HasDerivAt (fun _ : ℝ => C y) ((0 : _ →L[ℂ] _) y) ω := by
      rw [zero_apply]
      exact hasDerivAt_const ω _
    have hd := strongIsometry_hasDerivAt_apply (fun _ => C) 0 ω _ _ hc
      (stinespringLiftTangent_hasDerivAt V W ω hV x)
    change HasDerivAt (fun t => C (stinespringLift (V t) x)) (C (stinespringLiftTangent W x)) ω
    simpa only [zero_apply, add_zero] using hd
  have hd : HasDerivAt ψ dψ ω :=
    isometricProtocolState_hasDerivAt v (protocolDerivative W N) ω hderiv _ m
  have hunit (t : ℝ) : ‖ψ t‖ = 1 := by
    unfold ψ
    rw [norm_isometricProtocolState, norm_squareRootPurification]
  have hdecomp : protocolDerivative W N =
      fun k => protocolDerivative A N k + protocolDerivative B N k := by
    nth_rw 1 [hWB]
    funext k
    apply ContinuousLinearMap.ext
    intro x
    simp only [protocolDerivative, stinespringLiftTangent, comp_apply, TensorProduct.mapL_add_left,
      add_apply, map_add]
  have horth' (k : ℕ) (x y : protocolRows N E k) :
      ⟪v ω k x, protocolDerivative A N k y⟫_ℂ = 0 := by
    change ⟪krausPurificationIsometry (N k) _,
      krausPurificationIsometry (N k) _⟫_ℂ = 0
    rw [LinearIsometry.inner_map_map]
    exact stinespringLift_orthogonal (V ω) A horth x y
  have hbound (U : EuclideanSpace ℂ (Fin d) →L[ℂ] PurificationRows (Fin d) E)
      (k : ℕ) (x : protocolRows N E k) : ‖protocolDerivative U N k x‖ ≤ ‖U‖ * ‖x‖ := by
    change ‖(krausPurificationIsometry (N k)) (stinespringLiftTangent U x)‖ ≤ _
    rw [LinearIsometry.norm_map]
    exact stinespringLiftTangent_norm_le U x
  have hAsq' (k : ℕ) (x : protocolRows N E k) :
      ‖protocolDerivative A N k x‖^2 ≤ ‖stinespringGramDifference (V ω) W‖ * ‖x‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hbound A k x) 2
    rwa [mul_pow, hAsq] at h
  have hB' (k : ℕ) (x : protocolRows N E k) :
      ‖protocolDerivative B N k x‖ ≤ ‖stinespringConnection (V ω) W‖ * ‖x‖ :=
    (hbound B k x).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg x))
  have hdx : ‖dψ‖ ≤ Real.sqrt (m * ‖stinespringGramDifference (V ω) W‖) +
      m * ‖stinespringConnection (V ω) W‖ := by
    unfold dψ
    rw [hdecomp]
    exact isometricProtocolInsertions_norm_le (v ω) (protocolDerivative A N)
      (protocolDerivative B N) _ (norm_squareRootPurification _) _ _ horth' hAsq' hB' m
  obtain ⟨hρθ, hL, hF⟩ := purificationMarginal_path_information_le ψ ω dψ hunit hd
  have heq (t : ℝ) : purificationCross (ψ t) (ψ t) =
      stinespringProtocolOutput (V t) N ρ m := stinespringProtocolOutput_purifies (V t) N ρ m
  refine ⟨purificationMarginalTangent (ψ ω) dψ, ?_, ?_, ?_⟩
  · intro i j
    simpa only [purificationMarginal, heq] using hρθ i j
  · simpa only [purificationMarginal, heq] using hL
  · intro L hL'
    have HH := hF L (by simpa only [purificationMarginal, heq] using hL')
    simp only [purificationMarginal, heq] at HH
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hdx 2
    linarith [sq_nonneg ‖⟪ψ ω, dψ⟫_ℂ‖]

end Complete

/-- The one-use finite-output bound for an arbitrary mixed input. This
version retains the full derivative norm, useful for a tensor of
independent probes treated as a single physical step. -/
theorem stinespringMarginalMap_information_le
    (V : ℝ → EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PurificationRows (Fin d) E)
    (W : EuclideanSpace ℂ (Fin d) →L[ℂ] PurificationRows (Fin d) E) (ω : ℝ)
    (hV : ∀ v, HasDerivAt (fun t => V t v) (W v) ω) (ρ : DensityMatrix d) :
    let output := fun t => stinespringMarginalMap (V t) ρ.mat
    ∃ A, (∀ i j, HasDerivAt (fun t => output t i j) (A i j) ω) ∧
      (∃ L, IsSLD (output ω) A L) ∧
      ∀ L, IsSLD (output ω) A L → sldInformation (output ω) L ≤ 4 * ‖W‖^2 := by
  let u := squareRootPurification ρ
  let ψ := fun t => stinespringLift (V t) u
  let dψ := stinespringLiftTangent W u
  have hd : HasDerivAt ψ dψ ω := stinespringLiftTangent_hasDerivAt V W ω hV u
  have hu : ‖u‖ = 1 := norm_squareRootPurification ρ
  have hunit (s : ℝ) : ‖ψ s‖ = 1 := (LinearIsometry.norm_map _ _).trans hu
  have heq (s : ℝ) : purificationCross (ψ s) (ψ s) = stinespringMarginalMap (V s) ρ.mat :=
    (stinespringLift_cross (V s) u u).trans
      (congrArg (stinespringMarginalMap (V s)) (squareRootPurification_cross ρ))
  obtain ⟨hρ, hL, hF⟩ := purificationMarginal_path_information_le ψ ω dψ hunit hd
  refine ⟨purificationMarginalTangent (ψ ω) dψ, ?_, ?_, ?_⟩
  · intro i j
    simpa only [purificationMarginal, heq] using hρ i j
  · simpa only [purificationMarginal, heq] using hL
  · intro L hL'
    have hinfo := hF L (by simpa only [purificationMarginal, heq] using hL')
    simp only [purificationMarginal, heq] at hinfo
    have hn : ‖dψ‖ ≤ ‖W‖ := by
      simpa only [dψ, hu, mul_one] using stinespringLiftTangent_norm_le W u
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    linarith [sq_nonneg ‖⟪ψ ω, dψ⟫_ℂ‖]


end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
