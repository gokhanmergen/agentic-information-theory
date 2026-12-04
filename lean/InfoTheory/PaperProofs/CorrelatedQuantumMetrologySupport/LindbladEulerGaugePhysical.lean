import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerGaugePath
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerZeroGaugePhysical

/-! The finite Stinespring bound with a frequency-dependent gauge on
the fresh environment. The physical circuit is exactly the normalized
Euler circuit. -/

open InfoTheory ContinuousLinearMap
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace InnerProduct Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {K : Type*} [Fintype K] {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Probe" => EuclideanSpace ℂ (Fin d)
local notation "Idx" => Fin (Fintype.card (Option K))
local notation "Rows" => PurificationRows (Fin d) (EuclideanSpace ℂ Idx)

private def krausStack (A : Idx → Mat) : Probe →L[ℂ] Rows :=
  ({
    toFun := fun x => WithLp.toLp 2 fun i => WithLp.toLp 2 fun k =>
      ∑ j, A k i j * x j
    map_add' := by
      intro x y
      apply PiLp.ext
      intro i
      apply PiLp.ext
      intro k
      simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      apply PiLp.ext
      intro i
      apply PiLp.ext
      intro k
      simp [Finset.mul_sum,mul_left_comm]
  } : Probe →ₗ[ℂ] Rows).toContinuousLinearMap

private def krausStackAt (x : Probe) : (Idx → Mat) →L[ℝ] Rows :=
  ({
    toFun := fun A => krausStack A x
    map_add' := by
      intro A B
      apply PiLp.ext
      intro i
      apply PiLp.ext
      intro k
      change (∑ j, (A k i j+B k i j)*x j) = _
      simp [add_mul,Finset.sum_add_distrib,krausStack]
    map_smul' := by
      intro r A
      apply PiLp.ext
      intro i
      apply PiLp.ext
      intro k
      change (∑ j, (r • A k i j)*x j) = _
      simp [Complex.real_smul,Finset.mul_sum,mul_assoc,krausStack]
  } : (Idx → Mat) →ₗ[ℝ] Rows).toContinuousLinearMap

private theorem krausStack_adjoint_comp (A B : Idx → Mat) :
    (krausStack A)† ∘L krausStack B =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (∑ k, (A k)ᴴ * B k) := by
  let L := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change ⟪x, ((krausStack A)†) (krausStack B y)⟫_ℂ = ⟪x,L (∑ k, (A k)ᴴ*B k) y⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h (C : Idx → Mat) (z : Probe) (i : Fin d) (k : Idx) :
      krausStack C z i k = L (C k) z i := by
    change (∑ j, C k i j*z j) = (L (C k) z) i
    exact (congrFun (Matrix.ofLp_toEuclideanCLM (C k) z) i).symm
  calc
    _ = ∑ k, ⟪L (A k) x,L (B k) y⟫_ℂ := by
      simp only [PiLp.inner_apply,h]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [map_sum]
      simp only [sum_apply,inner_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul,show L (A k)ᴴ = (L (A k))† from map_star L (A k)]
      change ⟪L (A k) x,L (B k) y⟫_ℂ = ⟪x,((L (A k))†) (L (B k) y)⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right]

private def eulerGaugedNumberedChannel (H : Mat) (hH : H.IsHermitian) (J : K → Mat)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (hη : η.IsHermitian)
    (ω δ w : ℝ) (hδ : 0 ≤ δ) : QuantumChannel d d :=
  indexedKrausChannel (Equiv.refl _) (Equiv.refl _) (lindbladEulerGaugedKraus H J h₀ a η ω δ w)
    (lindbladEulerGaugedKraus_complete H hH J h₀ a η hη ω δ w hδ)

private theorem eulerGaugedNumberedChannel_apply (H : Mat) (hH : H.IsHermitian) (J : K → Mat)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (hη : η.IsHermitian)
    (ω δ w : ℝ) (hδ : 0 ≤ δ) (ρ : Mat) :
    (eulerGaugedNumberedChannel H hH J h₀ a η hη ω δ w hδ).applyMat ρ = lindbladEulerStep H J w δ ρ := by
  rw [← lindbladEulerGaugedKraus_apply H J h₀ a η hη ω δ w hδ ρ]
  simpa [eulerGaugedNumberedChannel] using indexedKrausChannel_apply (Equiv.refl _) (Equiv.refl _)
    (lindbladEulerGaugedKraus H J h₀ a η ω δ w)
    (lindbladEulerGaugedKraus_complete H hH J h₀ a η hη ω δ w hδ) ρ

/-- The refined mixed-state physical Euler circuit obeys the exact
finite bound from the real step duration and the two scaled gauge
coefficients. The output tangent is the actual frequency derivative. -/
theorem lindbladEulerControlledOutput_gauged_information_le (H : Mat) (hH : H.IsHermitian)
    (J : K → Mat) (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (hη : η.IsHermitian)
    (ω δ : ℝ) (hδ : 0 ≤ δ) (C : ℕ → QuantumChannel d d) (ρ : DensityMatrix d) (m : ℕ) :
    let A := lindbladEulerGaugeScaledAlpha H J h₀ a η ω δ
    let B := lindbladEulerGaugeScaledBeta H J h₀ a η ω δ
    let output := fun w => lindbladEulerControlledOutput H J w δ C ρ m
    ∃ X, (∀ i j, HasDerivAt (fun w => output w i j) (X i j) ω) ∧
      (∃ L, IsSLD (output ω) X L) ∧
      ∀ L, IsSLD (output ω) X L → sldInformation (output ω) L ≤
        4*(Real.sqrt (((m:ℝ)*δ)*‖A - δ • B^2‖) + ((m:ℝ)*δ)*‖B‖)^2 := by
  classical
  let Q (w : ℝ) := eulerGaugedNumberedChannel H hH J h₀ a η hη ω δ w hδ
  let V (w : ℝ) : Probe →ₗᵢ[ℂ] Rows := krausPurificationIsometry (E := ℂ) (Q w)
  let L (w : ℝ) (k : Idx) := (Q w).kraus k
  let D (k : Idx) := lindbladEulerGaugedDerivative H J h₀ a η ω δ ((Fintype.equivFin (Option K)).symm k)
  let W := krausStack D
  have hv (w : ℝ) : (V w).toContinuousLinearMap = krausStack (L w) := rfl
  have hd (x : Probe) : HasDerivAt (fun w => V w x) (W x) ω := by
    have hL (k : Idx) : HasDerivAt (fun w => L w k) (D k) ω := by
      simpa only [L,Q,eulerGaugedNumberedChannel,indexedKrausChannel,Matrix.reindex_refl_refl,D] using
        lindbladEulerGaugedKraus_hasDerivAt H J h₀ a η ω δ ((Fintype.equivFin (Option K)).symm k)
    exact (krausStackAt x).hasFDerivAt.comp_hasDerivAt ω (hasDerivAt_pi.2 hL)
  let T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  let A := lindbladEulerGaugeScaledAlpha H J h₀ a η ω δ
  let B := lindbladEulerGaugeScaledBeta H J h₀ a η ω δ
  let kFin := (Fintype.equivFin (Option K)).symm
  let DG := lindbladEulerGaugedDerivative H J h₀ a η ω δ
  let K₀ := lindbladEulerKraus H J ω δ
  have hGram : W† ∘L W = T (δ • A) := by
    change (krausStack D)† ∘L krausStack D = _
    rw [krausStack_adjoint_comp]
    congr 1
    have he := kFin.sum_comp (fun k : Option K => (DG k)ᴴ*DG k)
    change (∑ k, (DG (kFin k))ᴴ * DG (kFin k)) = _
    rw [he]
    exact lindbladEulerGaugedDerivative_gram H J h₀ a η ω δ hδ
  have hConn : stinespringConnection (V ω) W = T (δ • B) := by
    unfold stinespringConnection
    rw [hv]
    change Complex.I • ((krausStack D)† ∘L krausStack (L ω)) = _
    rw [krausStack_adjoint_comp,← map_smul]
    congr 1
    have hL (k : Idx) : L ω k = K₀ (kFin k) := by
      simp [L,Q,eulerGaugedNumberedChannel,indexedKrausChannel,K₀,kFin]
    simp_rw [hL]
    have he := kFin.sum_comp (fun k : Option K => (DG k)ᴴ*K₀ k)
    change Complex.I • (∑ k, (DG (kFin k))ᴴ * K₀ (kFin k)) = _
    rw [he]
    exact lindbladEulerGaugedDerivative_connection H J h₀ a η ω δ hδ
  have hdiff : stinespringGramDifference (V ω) W = T (δ • (A-δ • B^2)) := by
    unfold stinespringGramDifference
    rw [hGram,hConn,← mul_def,← map_mul,← map_sub]
    congr 1
    rw [smul_sub,pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hout (w : ℝ) (n : ℕ) : stinespringProtocolOutput (V w) C ρ n =
      lindbladEulerControlledOutput H J w δ C ρ n := by
    induction n with
    | zero => rfl
    | succ n hn =>
      rw [stinespringProtocolOutput,lindbladEulerControlledOutput,hn]
      change (C n).applyMat (stinespringMarginalMap (krausPurificationIsometry (E := ℂ) (Q w)) _) = _
      rw [krausPurificationIsometry_marginalMap,eulerGaugedNumberedChannel_apply]
  have h := stinespringProtocolOutput_information_le V W ω hd C ρ m
  have hTnorm (X : Mat) : ‖T X‖ = ‖X‖ := (Matrix.cstar_norm_def X).symm
  simpa only [hout,hdiff,hConn,hTnorm,norm_smul,Real.norm_of_nonneg hδ,mul_assoc,A,B] using h

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
