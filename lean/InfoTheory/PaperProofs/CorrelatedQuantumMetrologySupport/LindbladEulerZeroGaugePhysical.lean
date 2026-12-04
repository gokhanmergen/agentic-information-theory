import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerZeroGauge
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringAncilla

/-! The finite Kraus dilation gives the ungauged physical adaptive bound. -/

open InfoTheory ContinuousLinearMap
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace InnerProduct Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {K : Type*} [Fintype K] {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Probe" => EuclideanSpace ℂ (Fin d)
local notation "Env" => EuclideanSpace ℂ (Fin (Fintype.card (Option K)))
local notation "Rows" => PurificationRows (Fin d) Env
local notation "Idx" => Fin (Fintype.card (Option K))

/-- The actual normalized Euler Kraus channel's isometric dilation, with finite environment. -/
def lindbladEulerIsometry (H : Mat) (hH : H.IsHermitian) (J : K → Mat)
    (ω δ : ℝ) (hδ : 0 ≤ δ) : Probe →ₗᵢ[ℂ] Rows :=
  krausPurificationIsometry (E := ℂ) (lindbladEulerChannel H hH J ω δ hδ)

private def eulerSignalFactor (H : Mat) (δ : ℝ) : Probe →L[ℂ] Probe :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) ((-Complex.I * (δ : ℂ)) • H)

/-- Tangent of the isometric Euler dilation, before any environmental gauge. -/
def lindbladEulerIsometryTangent (H : Mat) (hH : H.IsHermitian) (J : K → Mat)
    (ω δ : ℝ) (hδ : 0 ≤ δ) : Probe →L[ℂ] Rows :=
  (lindbladEulerIsometry H hH J ω δ hδ).toContinuousLinearMap ∘L eulerSignalFactor H δ

private def eulerKrausVectorCLM (x : Probe) : (Idx → Mat) →L[ℝ] Rows :=
  ({
    toFun := fun M => WithLp.toLp 2 fun i => WithLp.toLp 2 fun k =>
      ∑ j, M k i j * x j
    map_add' := by
      intro A B
      apply PiLp.ext
      intro i
      apply PiLp.ext
      intro k
      simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro r A
      apply PiLp.ext
      intro i
      apply PiLp.ext
      intro k
      simp [Complex.real_smul, Finset.mul_sum, mul_assoc]
  } : (Idx → Mat) →ₗ[ℝ] Rows).toContinuousLinearMap

private theorem lindbladEulerIsometry_apply (H : Mat) (hH : H.IsHermitian) (J : K → Mat)
    (ω δ : ℝ) (hδ : 0 ≤ δ) (x : Probe) (i : Fin d) (k : Idx) :
    lindbladEulerIsometry H hH J ω δ hδ x i k =
      ∑ j, (lindbladEulerChannel H hH J ω δ hδ).kraus k i j * x j := rfl

/-- The frequency derivative of the isometry agrees with the fixed right signal generator. -/
theorem lindbladEulerIsometry_hasDerivAt (H : Mat) (hH : H.IsHermitian) (J : K → Mat)
    (ω δ : ℝ) (hδ : 0 ≤ δ) (x : Probe) :
    HasDerivAt (fun w => lindbladEulerIsometry H hH J w δ hδ x)
      (lindbladEulerIsometryTangent H hH J ω δ hδ x) ω := by
  let A : Mat := (-Complex.I * (δ : ℂ)) • H
  let L (w : ℝ) (k : Idx) := (lindbladEulerChannel H hH J w δ hδ).kraus k
  have hL (k : Idx) : HasDerivAt (fun w => L w k) (L ω k * A) ω := by
    simpa only [L, lindbladEulerChannel, indexedKrausChannel, Matrix.reindex_refl_refl, A] using
      lindbladEulerKraus_hasDerivAt_frequency H J ω δ ((Fintype.equivFin (Option K)).symm k)
  have hF : HasDerivAt L (fun k => L ω k * A) ω := hasDerivAt_pi.2 hL
  have h := (eulerKrausVectorCLM (K := K) x).hasFDerivAt.comp_hasDerivAt ω hF
  apply h.congr_deriv
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro k
  change (∑ j, (L ω k * A) i j * x j) =
    lindbladEulerIsometry H hH J ω δ hδ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A x) i k
  rw [lindbladEulerIsometry_apply]
  change ((L ω k * A) *ᵥ x.ofLp) i =
    (L ω k *ᵥ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A) x).ofLp) i
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]

private theorem eulerSignalFactor_adjoint (H : Mat) (hH : H.IsHermitian) (δ : ℝ) :
    (eulerSignalFactor H δ)† = -eulerSignalFactor H δ := by
  let M : Mat := (-Complex.I * (δ : ℂ)) • H
  let e := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  change star (e M) = -(e M)
  rw [← map_star, ← map_neg]
  congr 1
  change (((-Complex.I * (δ : ℂ)) • H))ᴴ = -((-Complex.I * (δ : ℂ)) • H)
  rw [Matrix.conjTranspose_smul, hH.eq, ← neg_smul]
  congr 1
  simp

/-- The Euler dilation has zero perpendicular Gram and connection norm `δ‖H‖`. -/
theorem lindbladEulerIsometry_zeroGauge (H : Mat) (hH : H.IsHermitian) (J : K → Mat)
    (ω δ : ℝ) (hδ : 0 ≤ δ) :
    stinespringGramDifference (lindbladEulerIsometry H hH J ω δ hδ)
        (lindbladEulerIsometryTangent H hH J ω δ hδ) = 0 ∧
      ‖stinespringConnection (lindbladEulerIsometry H hH J ω δ hδ)
        (lindbladEulerIsometryTangent H hH J ω δ hδ)‖ = δ * ‖H‖ := by
  let V := lindbladEulerIsometry H hH J ω δ hδ
  let T := eulerSignalFactor H δ
  let W := lindbladEulerIsometryTangent H hH J ω δ hδ
  have hd : T† = -T := eulerSignalFactor_adjoint H hH δ
  have hWV : W† ∘L V.toContinuousLinearMap = T† := by
    change (V.toContinuousLinearMap ∘L T)† ∘L V.toContinuousLinearMap = _
    rw [adjoint_comp, comp_assoc, V.adjoint_comp_self]
    rfl
  have hWW : W† ∘L W = T† ∘L T := by
    change W† ∘L (V.toContinuousLinearMap ∘L T) = _
    rw [← comp_assoc, hWV]
  have hConn : stinespringConnection V W = Complex.I • T† := by
    rw [stinespringConnection, hWV]
  constructor
  · change stinespringGramDifference V W = 0
    rw [stinespringGramDifference, hWW, hConn, smul_comp, comp_smul, smul_smul,
      ← pow_two, Complex.I_sq, neg_one_smul]
    rw [show T† ∘L T† = -(T† ∘L T) by nth_rw 2 [hd]; rw [comp_neg], neg_neg, sub_self]
  · change ‖stinespringConnection V W‖ = _
    rw [hConn, norm_smul, Complex.norm_I, one_mul, hd, norm_neg]
    change ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) ((-Complex.I * (δ : ℂ)) • H)‖ = _
    rw [← Matrix.cstar_norm_def, norm_smul, norm_mul, norm_neg, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_of_nonneg hδ]

private theorem sum_reverse_three {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ b, ∑ a, f a b c := calc
  _ = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
  _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Tracing out the finite Kraus index recovers the numbered channel on any matrix. -/
theorem krausPurificationIsometry_marginalMap (N : QuantumChannel d d) (ρ : Mat) :
    stinespringMarginalMap (krausPurificationIsometry (E := ℂ) N) ρ = N.applyMat ρ := by
  have hb (i a : Fin d) (k : Fin N.numKraus) :
      krausPurificationIsometry (E := ℂ) N (EuclideanSpace.single i (1 : ℂ)) a k =
      N.kraus k a i := by
    change (∑ j, N.kraus k a j * EuclideanSpace.single i (1 : ℂ) j) = _
    simp [PiLp.single_apply]
  ext a b
  simp only [stinespringMarginalMap, Matrix.of_apply, PiLp.inner_apply, hb,
    RCLike.inner_apply, Finset.mul_sum, QuantumChannel.applyMat, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [sum_reverse_three]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [starRingEnd_apply]
  ring

/-- Tracing out the fresh Kraus index gives the actual Euler channel on any matrix. -/
theorem lindbladEulerIsometry_marginalMap (H : Mat) (hH : H.IsHermitian) (J : K → Mat)
    (ω δ : ℝ) (hδ : 0 ≤ δ) (ρ : Mat) :
    stinespringMarginalMap (lindbladEulerIsometry H hH J ω δ hδ) ρ =
      lindbladEulerStep H J ω δ ρ :=
  (krausPurificationIsometry_marginalMap (lindbladEulerChannel H hH J ω δ hδ) ρ).trans
    (lindbladEulerChannel_apply H hH J ω δ hδ ρ)

/-- Composition of an equal-duration Euler evolution with arbitrary fixed finite CPTP
controls on the entire retained system. -/
def lindbladEulerControlledOutput (H : Mat) (J : K → Mat) (ω δ : ℝ)
    (N : ℕ → QuantumChannel d d) (ρ : DensityMatrix d) : ℕ → Mat
  | 0 => ρ.mat
  | m + 1 => (N m).applyMat (lindbladEulerStep H J ω δ (lindbladEulerControlledOutput H J ω δ N ρ m))

private theorem lindbladEulerControlledOutput_eq (H : Mat) (hH : H.IsHermitian)
    (J : K → Mat) (ω δ : ℝ) (hδ : 0 ≤ δ) (N : ℕ → QuantumChannel d d)
    (ρ : DensityMatrix d) (m : ℕ) :
    stinespringProtocolOutput (lindbladEulerIsometry H hH J ω δ hδ) N ρ m =
      lindbladEulerControlledOutput H J ω δ N ρ m := by
  induction m with
  | zero => rfl
  | succ m hm =>
    rw [stinespringProtocolOutput, lindbladEulerControlledOutput, hm,
      lindbladEulerIsometry_marginalMap]

/-- Mixed initial states and arbitrary interleaved CPTP controls obey the
ungauged Hamiltonian information bound at every finite equal-step discretization. -/
theorem lindbladEulerControlledOutput_information_le (H : Mat) (hH : H.IsHermitian)
    (J : K → Mat) (ω δ : ℝ) (hδ : 0 ≤ δ) (N : ℕ → QuantumChannel d d)
    (ρ : DensityMatrix d) (m : ℕ) :
    let output := fun w => lindbladEulerControlledOutput H J w δ N ρ m
    ∃ A, (∀ i j, HasDerivAt (fun w => output w i j) (A i j) ω) ∧
      (∃ L, IsSLD (output ω) A L) ∧
      ∀ L, IsSLD (output ω) A L → sldInformation (output ω) L ≤
        4 * (((m : ℝ) * δ) * ‖H‖)^2 := by
  have h := stinespringProtocolOutput_information_le
    (fun w => lindbladEulerIsometry H hH J w δ hδ)
    (lindbladEulerIsometryTangent H hH J ω δ hδ) ω
    (lindbladEulerIsometry_hasDerivAt H hH J ω δ hδ) N ρ m
  obtain ⟨hZero, hNorm⟩ := lindbladEulerIsometry_zeroGauge H hH J ω δ hδ
  simpa only [lindbladEulerControlledOutput_eq, hZero, hNorm, norm_zero, mul_zero,
    Real.sqrt_zero, zero_add, mul_assoc] using h

end

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerIsometry_hasDerivAt,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerIsometry_zeroGauge,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.krausPurificationIsometry_marginalMap,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerIsometry_marginalMap,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerControlledOutput_information_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
