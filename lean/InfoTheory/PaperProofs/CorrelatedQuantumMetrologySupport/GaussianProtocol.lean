import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianOperatorMoments
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringAncilla

/-! The physical controlled dephasing output and its gauge-wise QFI bound. -/

open InfoTheory MeasureTheory ContinuousLinearMap
open scoped BigOperators InnerProductSpace InnerProduct Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S X : Type*} [Fintype S] [MeasurableSpace X] (μ : Measure X)

private def coordinateLp (i : S) :
    Lp (EuclideanSpace ℂ S) 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ContinuousLinearMap.compLpL 2 μ (EuclideanSpace.proj (𝕜 := ℂ) i)

private def lpCoordinateRows :
    Lp (EuclideanSpace ℂ S) 2 μ →ₗ[ℂ] PurificationRows S (Lp ℂ 2 μ) where
  toFun x := WithLp.toLp 2 fun i => coordinateLp μ i x
  map_add' x y := by
    apply PiLp.ext
    intro i
    exact map_add (coordinateLp μ i) x y
  map_smul' a x := by
    apply PiLp.ext
    intro i
    exact map_smul (coordinateLp μ i) a x

private theorem ae_lpCoordinateRows (v : Lp (EuclideanSpace ℂ S) 2 μ) (i : S) :
    lpCoordinateRows μ v i =ᵐ[μ] fun ξ => v ξ i :=
  ContinuousLinearMap.coeFn_compLpL (EuclideanSpace.proj (𝕜 := ℂ) i) v

set_option maxHeartbeats 1000000 in
private theorem lpCoordinateRows_inner (v w : Lp (EuclideanSpace ℂ S) 2 μ) :
    ⟪lpCoordinateRows μ v, lpCoordinateRows μ w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp_rw [MeasureTheory.L2.inner_def]
  rw [← integral_finsetSum _ (fun i _ => MeasureTheory.L2.integrable_inner
    (lpCoordinateRows μ v i) (lpCoordinateRows μ w i))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 (ae_lpCoordinateRows μ v), ae_all_iff.2 (ae_lpCoordinateRows μ w)]
    with ξ hv hw
  simp only [PiLp.inner_apply, hv, hw]

/-- Coordinate decomposition of the Gaussian dilation's Hilbert space.
The map preserves the norm and inner product exactly. -/
def lpCoordinateRowsIsometry : Lp (EuclideanSpace ℂ S) 2 μ →ₗᵢ[ℂ]
    PurificationRows S (Lp ℂ 2 μ) where
  toLinearMap := lpCoordinateRows μ
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), lpCoordinateRows_inner]

variable {d : ℕ} {K : Type} [Fintype K]

/-- The Gaussian random-unitary dilation expressed in the finite output-row
representation used by the general controlled Stinespring theorem. -/
def gaugedGaussianRows (h : Fin d → ℝ) (J : K → Fin d → ℝ) (τ ω₀ ω : ℝ) (α : K → ℝ) :
    EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PurificationRows (Fin d)
      (Lp ℂ 2 (volume : Measure (K → ℝ))) :=
  (lpCoordinateRowsIsometry volume).comp (gaugedGaussianIsometry h J τ ω₀ ω α)

private theorem gaugedGaussianRows_ae (h : Fin d → ℝ) (J : K → Fin d → ℝ) (τ ω₀ ω : ℝ)
    (α : K → ℝ) (v : EuclideanSpace ℂ (Fin d)) (s : Fin d) :
    gaugedGaussianRows h J τ ω₀ ω α v s =ᵐ[volume] fun ξ =>
      gaugedGaussianEntry h J τ ω₀ ω α ξ s * v s := by
  have hc := ae_lpCoordinateRows volume (gaugedGaussianIsometry h J τ ω₀ ω α v) s
  filter_upwards [hc, gaugedGaussianIsometry_apply_ae h J τ ω₀ ω α v] with ξ h₁ h₂
  change ((lpCoordinateRows volume (gaugedGaussianIsometry h J τ ω₀ ω α v)) s) ξ = _
  rw [h₁, h₂]
  rfl

private theorem gaugedGaussianRows_basis_zero (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (τ ω₀ ω : ℝ) (α : K → ℝ) (i s : Fin d) (hi : i ≠ s) :
    gaugedGaussianRows h J τ ω₀ ω α (EuclideanSpace.single i (1 : ℂ)) s = 0 := by
  apply Lp.ext
  filter_upwards [gaugedGaussianRows_ae h J τ ω₀ ω α (EuclideanSpace.single i 1) s,
    Lp.coeFn_zero (α := K → ℝ) (E := ℂ) (p := 2) (μ := volume)] with ξ h₁ h₂
  exact h₁.trans (by simp [Ne.symm hi, h₂])

private theorem gaugedGaussianRows_basis_ae (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (τ ω₀ ω : ℝ) (α : K → ℝ) (s : Fin d) :
    gaugedGaussianRows h J τ ω₀ ω α (EuclideanSpace.single s (1 : ℂ)) s =ᵐ[volume] fun ξ =>
      gaugedGaussianEntry h J τ ω₀ ω α ξ s :=
  (gaugedGaussianRows_ae h J τ ω₀ ω α (EuclideanSpace.single s 1) s).trans
    (Filter.Eventually.of_forall fun _ => by simp)

private theorem scaled_lp_inner_integral {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (u v : Lp ℂ 2 μ) (f g : Y → ℂ) (hu : u =ᵐ[μ] f) (hv : v =ᵐ[μ] g) (z : ℂ) :
    z * ⟪u,v⟫_ℂ = ∫ y, g y * z * star (f y) ∂μ := by
  rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hu, hv] with y h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply]
  change z * (g y * star (f y)) = _
  ring

/-- The physical matrix channel, for any real Gaussian gauge, is the exact
commuting dephasing step. -/
theorem gaugedGaussianRows_marginalMap (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (τ ω₀ ω : ℝ) (hτ : 0 ≤ τ) (α : K → ℝ) (P : Matrix (Fin d) (Fin d) ℂ) :
    stinespringMarginalMap (gaugedGaussianRows h J τ ω₀ ω α) P =
      diagonalDephasingStep h J ω τ P := by
  classical
  let V := gaugedGaussianRows h J τ ω₀ ω α
  let u : Fin d → Fin d → Lp ℂ 2 (volume : Measure (K → ℝ)) :=
    fun i s => V (EuclideanSpace.single i (1 : ℂ)) s
  have hz (i s : Fin d) (hi : i ≠ s) : u i s = 0 :=
    gaugedGaussianRows_basis_zero h J τ ω₀ ω α i s hi
  ext a b
  change (∑ i, ∑ j, P i j * ⟪u j b, u i a⟫_ℂ) = _
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · have hc := scaled_lp_inner_integral (u b b) (u a a) _ _
        (gaugedGaussianRows_basis_ae h J τ ω₀ ω α b)
        (gaugedGaussianRows_basis_ae h J τ ω₀ ω α a) (P a b)
      exact hc.trans (gaugedGaussian_reduced_apply h J τ ω₀ ω hτ α P a b)
    · intro j _ hj
      rw [hz j b hj, inner_zero_left, mul_zero]
    · simp
  · intro i _ hi
    simp only [hz i a hi, inner_zero_right, mul_zero, Finset.sum_const_zero]
  · simp

/-- Physical dephasing on probe matrix blocks with a fixed noiseless
ancilla. Both diagonal and off-diagonal ancilla blocks are propagated. -/
def diagonalDephasingWithAncilla {a : ℕ} (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (P : Matrix (Fin (a*d)) (Fin (a*d)) ℂ) : Matrix (Fin (a*d)) (Fin (a*d)) ℂ :=
  Matrix.of fun x y =>
    let (r,i) := (finProdFinEquiv (m := a) (n := d)).symm x
    let (s,j) := (finProdFinEquiv (m := a) (n := d)).symm y
    diagonalDephasingStep h J ω τ
      (Matrix.of fun k l => P (stinespringBlockIndex r k) (stinespringBlockIndex s l)) i j

theorem gaugedGaussianRows_channelWithAncilla {a : ℕ}
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (τ ω₀ ω : ℝ) (hτ : 0 ≤ τ) (α : K → ℝ)
    (P : Matrix (Fin (a*d)) (Fin (a*d)) ℂ) :
    stinespringChannelWithAncilla (gaugedGaussianRows h J τ ω₀ ω α) P =
      diagonalDephasingWithAncilla h J ω τ P := by
  ext i j
  simp only [stinespringChannelWithAncilla, diagonalDephasingWithAncilla,
    Matrix.of_apply, gaugedGaussianRows_marginalMap h J τ ω₀ ω hτ α]

/-- Physical equal-step dephasing and finite controls on the joint
retained probe and noiseless ancilla. -/
def diagonalControlledOutput {a : ℕ} (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (C : ℕ → QuantumChannel (a*d) (a*d)) (ρ : DensityMatrix (a*d)) :
    ℕ → Matrix (Fin (a*d)) (Fin (a*d)) ℂ
  | 0 => ρ.mat
  | m+1 => (C m).applyMat
      (diagonalDephasingWithAncilla h J ω τ (diagonalControlledOutput h J ω τ C ρ m))

theorem gaugedGaussianProtocol_eq_diagonalControlledOutput {a : ℕ}
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (τ ω₀ ω : ℝ) (hτ : 0 ≤ τ) (α : K → ℝ)
    (C : ℕ → QuantumChannel (a*d) (a*d)) (ρ : DensityMatrix (a*d)) (m : ℕ) :
    stinespringAncillaProtocolOutput (gaugedGaussianRows h J τ ω₀ ω α) C ρ m =
      diagonalControlledOutput h J ω τ C ρ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [stinespringAncillaProtocolOutput, diagonalControlledOutput,
      gaugedGaussianRows_channelWithAncilla h J τ ω₀ ω hτ, ih]

def shiftedSignalOperator (h : Fin d → ℝ) (J : K → Fin d → ℝ) (α : K → ℝ) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  diagonalProbeMultiplier (fun s => (gaugedSignal h J α s : ℂ))

private theorem exists_gaugedGaussianRows_tangent
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (τ ω₀ : ℝ) (hτ : 0 ≤ τ) (α : K → ℝ) :
    ∃ W : EuclideanSpace ℂ (Fin d) →L[ℂ]
        PurificationRows (Fin d) (Lp ℂ 2 (volume : Measure (K → ℝ))),
      (∀ v, HasDerivAt (fun t => gaugedGaussianRows h J τ ω₀ t α v) (W v) ω₀) ∧
        (let V := gaugedGaussianRows h J τ ω₀ ω₀ α
         let T := shiftedSignalOperator h J α
         let c := τ / 4 * ∑ k, (α k)^2
         stinespringGramDifference V W = (c : ℂ) • ContinuousLinearMap.id ℂ _ ∧
         stinespringConnection V W = ((-τ : ℝ) : ℂ) • T ∧
         W† ∘L W = (c : ℂ) • ContinuousLinearMap.id ℂ _ + ((τ : ℂ)^2) • (T ∘L T)) := by
  obtain ⟨W, hW⟩ := exists_gaugedGaussianIsometry_strongDerivative h J τ ω₀ hτ α
  let R := lpCoordinateRowsIsometry (S := Fin d) (volume : Measure (K → ℝ))
  let D := R.toContinuousLinearMap
  let A := (gaugedGaussianIsometry h J τ ω₀ ω₀ α).toContinuousLinearMap
  let T := shiftedSignalOperator h J α
  let c := τ / 4 * ∑ k, (α k)^2
  have hD : D† ∘L D = ContinuousLinearMap.id ℂ _ := R.adjoint_comp_self
  have hcontract (B : EuclideanSpace ℂ (Fin d) →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin d)) 2 (volume : Measure (K → ℝ))) :
      (D ∘L W)† ∘L (D ∘L B) = W† ∘L B := by
    rw [ContinuousLinearMap.adjoint_comp, comp_assoc (W†) (D†), ← comp_assoc (D†) D B, hD, id_comp]
  have hc := gaugedGaussian_adjoint_moments h J τ ω₀ hτ α W (fun v => (hW v).1)
  refine ⟨D ∘L W, fun v => (D.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt ω₀ (hW v).2,
    ?_, ?_, ?_⟩
  · unfold stinespringGramDifference stinespringConnection
    change (D ∘L W)† ∘L (D ∘L W) - (Complex.I • ((D ∘L W)† ∘L (D ∘L A))) ∘L
      (Complex.I • ((D ∘L W)† ∘L (D ∘L A))) = _
    rw [hcontract, hcontract]
    exact hc.2.2
  · change Complex.I • ((D ∘L W)† ∘L (D ∘L A)) = _
    rw [hcontract, hc.2.1]
    ext v s
    change (↑(-(τ * gaugedSignal h J α s)) : ℂ) * v s =
      -((τ : ℂ)) * ((gaugedSignal h J α s : ℂ) * v s)
    push_cast
    ring
  · change (D ∘L W)† ∘L (D ∘L W) = _
    rw [hcontract, hc.1]
    ext v s
    change (↑(c + (τ * gaugedSignal h J α s)^2) : ℂ) * v s =
      (c : ℂ) * v s + (τ : ℂ)^2 *
        ((gaugedSignal h J α s : ℂ) * ((gaugedSignal h J α s : ℂ) * v s))
    push_cast
    ring

private theorem sqrt_quarter_mul (a : ℝ) (ha : 0 ≤ a) :
    Real.sqrt (a / 4) = Real.sqrt a / 2 := by
  have hfour : Real.sqrt 4 = 2 := by
    convert Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ)) using 1
    norm_num
  rw [Real.sqrt_div ha, hfour]

/-- The finite controlled channel has the adaptive gauge-wise bound at
total time m*τ for every initial density matrix and all fixed controls. -/
theorem diagonalControlledOutput_information_le {a : ℕ}
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (τ ω₀ : ℝ) (hτ : 0 ≤ τ) (α : K → ℝ)
    (C : ℕ → QuantumChannel (a*d) (a*d)) (ρ : DensityMatrix (a*d)) (m : ℕ) :
    let t := m * τ
    let output := fun ω => diagonalControlledOutput h J ω τ C ρ m
    ∃ A, (∀ i j, HasDerivAt (fun ω => output ω i j) (A i j) ω₀) ∧
      (∃ L, IsSLD (output ω₀) A L) ∧
      ∀ L, IsSLD (output ω₀) A L → sldInformation (output ω₀) L ≤
        (Real.sqrt (t * ∑ k, (α k)^2) + 2 * t * ‖shiftedSignalOperator h J α‖)^2 := by
  obtain ⟨W, hW, hA, hB, _⟩ := exists_gaugedGaussianRows_tangent h J τ ω₀ hτ α
  obtain ⟨B, hB', hL, hF⟩ := stinespringAncillaProtocolOutput_information_le
    (fun t => gaugedGaussianRows h J τ ω₀ t α) W ω₀ hW C ρ m
  simp only [gaugedGaussianProtocol_eq_diagonalControlledOutput h J τ ω₀ _ hτ α] at hB' hL hF
  refine ⟨B, hB', hL, fun L hSLD => (hF L hSLD).trans ?_⟩
  rw [hA, hB, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg hτ, abs_of_nonneg (by positivity : 0 ≤ τ / 4 * ∑ k, (α k)^2)]
  have hb : (m : ℝ) * (τ/4 * ∑ k, (α k)^2) *
      ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))‖ ≤ (m * τ * ∑ k, (α k)^2) / 4 := by
    apply le_trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℂ)
      (E := EuclideanSpace ℂ (Fin d))) (by positivity))
    ring_nf
    rfl
  have hr : Real.sqrt (m * (τ / 4 * ∑ k, (α k)^2) *
      ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))‖) ≤
      Real.sqrt (m * τ * ∑ k, (α k)^2) / 2 :=
    (Real.sqrt_le_sqrt hb).trans_eq (sqrt_quarter_mul _ (by positivity))
  calc
    _ ≤ 4 * (Real.sqrt (m * τ * ∑ k, (α k)^2) / 2 +
        m * (τ * ‖shiftedSignalOperator h J α‖))^2 := by
      gcongr
      simpa only [mul_assoc] using hr
    _ = _ := by ring

/-- The single-interrogation gauge-wise bound, including an arbitrary
retained ancilla and arbitrary mixed input. -/
theorem diagonalDephasingWithAncilla_information_le {a : ℕ}
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (τ ω₀ : ℝ) (hτ : 0 ≤ τ) (α : K → ℝ)
    (ρ : DensityMatrix (a*d)) :
    let output := fun ω => diagonalDephasingWithAncilla h J ω τ ρ.mat
    ∃ A, (∀ i j, HasDerivAt (fun ω => output ω i j) (A i j) ω₀) ∧
      (∃ L, IsSLD (output ω₀) A L) ∧
      ∀ L, IsSLD (output ω₀) A L → sldInformation (output ω₀) L ≤
        τ * ∑ k, (α k)^2 + 4 * τ^2 * ‖shiftedSignalOperator h J α‖^2 := by
  obtain ⟨W, hW, _, _, hG⟩ := exists_gaugedGaussianRows_tangent h J τ ω₀ hτ α
  obtain ⟨A, hA, hL, hF⟩ := stinespringChannelWithAncilla_information_le
    (fun t => gaugedGaussianRows h J τ ω₀ t α) W ω₀ hW ρ
  simp only [gaugedGaussianRows_channelWithAncilla h J τ ω₀ _ hτ α] at hA hL hF
  refine ⟨A, hA, hL, fun L hSLD => (hF L hSLD).trans ?_⟩
  rw [pow_two, ← ContinuousLinearMap.norm_adjoint_comp_self, hG]
  let T := shiftedSignalOperator h J α
  let c := τ/4 * ∑ k, (α k)^2
  have hc : 0 ≤ c := by positivity
  calc
    _ ≤ 4 * (‖(c : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))‖ +
          ‖((τ : ℂ)^2) • (T ∘L T)‖) := by gcongr; exact norm_add_le _ _
    _ ≤ 4 * (c + τ^2 * ‖T‖^2) := by
      rw [norm_smul, norm_smul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hc, abs_of_nonneg hτ, pow_two ‖T‖]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin d))) hc
      · exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le T T) (sq_nonneg τ)
    _ = _ := by dsimp [T, c]; ring

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
