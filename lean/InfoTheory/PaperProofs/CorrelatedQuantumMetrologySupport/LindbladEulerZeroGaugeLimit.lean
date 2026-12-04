import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerZeroGaugePhysical
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoverySuperoperator
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDLimit

/-! A finite controlled Lindblad circuit is the joint state and tangent
limit of normalized Euler circuits with identity controls inserted. -/

open InfoTheory Filter ContinuousLinearMap
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {K : Type*} [Fintype K] {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "End" => Mat →L[ℝ] Mat

/-- Apply the same linear sensing step before each fixed CPTP control. -/
def lindbladLinearControlledOutput (T : End) (C : ℕ → QuantumChannel d d) (ρ : Mat) : ℕ → Mat
  | 0 => ρ
  | m+1 => quantumChannelCLM (C m) (T (lindbladLinearControlledOutput T C ρ m))

private def lindbladLinearControlledTangent (T D : End)
    (C : ℕ → QuantumChannel d d) (ρ : Mat) : ℕ → Mat
  | 0 => 0
  | m+1 => quantumChannelCLM (C m)
      (D (lindbladLinearControlledOutput T C ρ m) + T (lindbladLinearControlledTangent T D C ρ m))

private theorem lindbladLinearControlledOutput_hasDerivAt {T : ℝ → End} {D : End} {u : ℝ}
    (hT : HasDerivAt T D u) (C : ℕ → QuantumChannel d d) (ρ : Mat) (m : ℕ) :
    HasDerivAt (fun w => lindbladLinearControlledOutput (T w) C ρ m)
      (lindbladLinearControlledTangent (T u) D C ρ m) u := by
  induction m with
  | zero => exact hasDerivAt_const u ρ
  | succ m hm =>
    let L := quantumChannelCLM (C m)
    have h := hT.clm_apply hm
    exact L.hasFDerivAt.comp_hasDerivAt u h

private theorem lindbladLinearControlledOutput_continuous (C : ℕ → QuantumChannel d d)
    (ρ : Mat) (m : ℕ) : Continuous (fun T : End => lindbladLinearControlledOutput T C ρ m) := by
  induction m with
  | zero => simpa only [lindbladLinearControlledOutput] using
      (continuous_const : Continuous (fun _ : End => ρ))
  | succ m ih =>
    simpa only [lindbladLinearControlledOutput, Function.comp_def, id_eq] using
      (quantumChannelCLM (C m)).continuous.comp (continuous_id.clm_apply ih)

private theorem lindbladLinearControlledTangent_continuous (C : ℕ → QuantumChannel d d)
    (ρ : Mat) (m : ℕ) :
    Continuous (fun P : End × End => lindbladLinearControlledTangent P.1 P.2 C ρ m) := by
  induction m with
  | zero => simpa only [lindbladLinearControlledTangent] using
      (continuous_const : Continuous (fun _ : End × End => (0 : Mat)))
  | succ m ih =>
    have hfst : Continuous (fun P : End × End => P.1) := continuous_fst
    have hsnd : Continuous (fun P : End × End => P.2) := continuous_snd
    have h := (lindbladLinearControlledOutput_continuous C ρ m).comp hfst
    simpa only [lindbladLinearControlledTangent, Function.comp_def, Pi.add_apply] using
      (quantumChannelCLM (C m)).continuous.comp
        ((hsnd.clm_apply h).add (hfst.clm_apply ih))

/-- Insert identity controls between each pair of original control times, using
`n+1` fine sensing steps per original step. -/
def eulerRefinedControls (C : ℕ → QuantumChannel d d) (n : ℕ)
    (k : ℕ) : QuantumChannel d d :=
  if k % (n+1) = n then C (k / (n+1)) else Bridge.idQuantumChannel d

private theorem eulerRefinedControls_apply (C : ℕ → QuantumChannel d d) (m n j : ℕ)
    (hj : j ≤ n) :
    eulerRefinedControls C n (m * (n+1) + j) =
      if j = n then C m else Bridge.idQuantumChannel d := by
  have hd : m * (n+1) + j = j + (n+1) * m := by ac_rfl
  rw [eulerRefinedControls, hd, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj), Nat.add_mul_div_left _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt (Nat.lt_succ_of_le hj), zero_add]

private theorem lindbladLinearControlledOutput_refine (T : End)
    (C : ℕ → QuantumChannel d d) (ρ : Mat) (m n : ℕ) :
    lindbladLinearControlledOutput T (eulerRefinedControls C n) ρ (m * (n+1)) =
      lindbladLinearControlledOutput (T ^ (n+1)) C ρ m := by
  induction m with
  | zero => simp [lindbladLinearControlledOutput]
  | succ m hm =>
    have hp (j : ℕ) (hj : j ≤ n) :
        lindbladLinearControlledOutput T (eulerRefinedControls C n) ρ (m * (n+1) + j) =
          (T ^ j) (lindbladLinearControlledOutput (T ^ (n+1)) C ρ m) := by
      induction j with
      | zero => simpa only [add_zero, pow_zero, one_apply_eq_self] using hm
      | succ j ih =>
        have hj' : j < n := Nat.succ_le_iff.mp hj
        rw [show m * (n+1) + (j+1) = m * (n+1) + j + 1 by omega,
          lindbladLinearControlledOutput, ih hj'.le, eulerRefinedControls_apply C m n j hj'.le,
          if_neg hj'.ne, quantumChannelCLM_apply, Bridge.idQuantumChannel_applyMat,
          pow_succ' T j, mul_apply_eq_comp]
    rw [Nat.succ_mul, show m * (n+1) + (n+1) = m * (n+1) + n + 1 by omega,
      lindbladLinearControlledOutput, hp n le_rfl, eulerRefinedControls_apply C m n n le_rfl,
      if_pos rfl, lindbladLinearControlledOutput, pow_succ' T n, mul_apply_eq_comp]

private theorem lindbladEulerControlledOutput_linear (H : Mat) (J : K → Mat) (u δ : ℝ)
    (C : ℕ → QuantumChannel d d) (ρ : DensityMatrix d) (m : ℕ) :
    lindbladEulerControlledOutput H J u δ C ρ m =
      lindbladLinearControlledOutput (lindbladEulerStep H J u δ) C ρ.mat m := by
  induction m with
  | zero => rfl
  | succ m hm =>
    rw [lindbladEulerControlledOutput, lindbladLinearControlledOutput, quantumChannelCLM_apply, hm]

/-- Erasing the inserted identity controls groups each block into an Euler power. -/
theorem lindbladEulerControlledOutput_refine (H : Mat) (J : K → Mat) (u δ : ℝ)
    (C : ℕ → QuantumChannel d d) (ρ : DensityMatrix d) (m n : ℕ) :
    lindbladEulerControlledOutput H J u δ (eulerRefinedControls C n) ρ (m * (n+1)) =
      lindbladLinearControlledOutput (lindbladEulerStep H J u δ ^ (n+1)) C ρ.mat m := by
  rw [lindbladEulerControlledOutput_linear, lindbladLinearControlledOutput_refine]

private theorem lindbladEulerControlledOutput_posSemidef (H : Mat) (hH : H.IsHermitian)
    (J : K → Mat) (u δ : ℝ) (hδ : 0 ≤ δ)
    (C : ℕ → QuantumChannel d d) (ρ : DensityMatrix d) (m : ℕ) :
    (lindbladEulerControlledOutput H J u δ C ρ m).PosSemidef := by
  suffices ∃ σ : DensityMatrix d, σ.mat = lindbladEulerControlledOutput H J u δ C ρ m by
    obtain ⟨σ,hσ⟩ := this
    rw [← hσ]
    exact σ.posSemidef
  induction m with
  | zero => exact ⟨ρ, rfl⟩
  | succ m hm =>
    obtain ⟨σ, hσ⟩ := hm
    refine ⟨Bridge.applyDensity (C m)
      (Bridge.applyDensity (lindbladEulerChannel H hH J u δ hδ) σ), ?_⟩
    change (C m).applyMat ((lindbladEulerChannel H hH J u δ hδ).applyMat σ.mat) = _
    rw [lindbladEulerControlledOutput, ← hσ, lindbladEulerChannel_apply]

private def controlledEntryCLM (i j : Fin d) : Mat →L[ℝ] ℂ :=
  ({
    toFun := fun X => X i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  } : Mat →ₗ[ℝ] ℂ).toContinuousLinearMap

private theorem lindbladPhysicalPowers_hasDerivAt (H : Mat) (J : K → Mat) (u τ : ℝ) :
    HasDerivAt (fun w => matrixLindbladEvolution H J w τ)
      (deriv (fun w => matrixLindbladEvolution H J w τ) u) u := by
  have h := hasDerivAt_frequency_exp_tangentLowerLeft (matrixLindbladianCLM H J 0)
    (matrixLindbladFrequencyTangent H) τ u
  have he : (fun w : ℝ => matrixLindbladEvolution H J w τ) =
      fun w : ℝ => NormedSpace.exp (τ • (matrixLindbladianCLM H J 0 +
        w • matrixLindbladFrequencyTangent H)) := by
    funext w
    rw [matrixLindbladEvolution, matrixLindbladianCLM_affine H J w]
  rw [he]
  exact h.congr_deriv h.deriv.symm

private theorem lindbladEulerPowers_hasDerivAt (H : Mat) (hH : H.IsHermitian)
    (J : K → Mat) (u δ : ℝ) (n : ℕ) :
    HasDerivAt (fun w => lindbladEulerStep H J w δ ^ n)
      (deriv (fun w => lindbladEulerStep H J w δ ^ n) u) u := by
  have h := hasDerivAt_pow_tangentLowerLeft
    (lindbladEulerStep_hasDerivAt_frequency H hH J u δ) n
  exact h.congr_deriv h.deriv.symm

/-- Finite linear controls preserve joint convergence of states and actual tangents.
Convergent eventual scalar bounds pass to the limiting SLD information. -/
theorem lindbladLinearControlledOutput_information_le_of_joint_step_limit
    {E : ℕ → ℝ → End} {T : ℝ → End} {u : ℝ}
    (hApprox : Tendsto (fun n => (E n u, deriv (E n) u)) atTop (𝓝 (T u, deriv T u)))
    (hE : ∀ n, HasDerivAt (E n) (deriv (E n) u) u) (hT : HasDerivAt T (deriv T u) u)
    (C : ℕ → QuantumChannel d d) (ρ : DensityMatrix d) (m : ℕ) (B L : Mat)
    (hB : ∀ i j, HasDerivAt
      (fun w => lindbladLinearControlledOutput (T w) C ρ.mat m i j) (B i j) u)
    (hL : IsSLD (lindbladLinearControlledOutput (T u) C ρ.mat m) B L)
    {c : ℕ → ℝ} {b : ℝ} (hc : Tendsto c atTop (𝓝 b))
    (hp : ∀ᶠ n : ℕ in atTop, (lindbladLinearControlledOutput (E n u) C ρ.mat m).PosSemidef)
    (href : ∀ᶠ n : ℕ in atTop,
      let output := fun w : ℝ => lindbladLinearControlledOutput (E n w) C ρ.mat m
      ∃ X M : Mat, (∀ i j, HasDerivAt (fun w => output w i j) (X i j) u) ∧
        IsSLD (output u) X M ∧ sldInformation (output u) M ≤ c n) :
    sldInformation (lindbladLinearControlledOutput (T u) C ρ.mat m) L ≤ b := by
  let Q (n : ℕ) := deriv (E n) u
  let D := deriv T u
  let σ (n : ℕ) (w : ℝ) := lindbladLinearControlledOutput (E n w) C ρ.mat m
  let X (n : ℕ) := lindbladLinearControlledTangent (E n u) (Q n) C ρ.mat m
  let σLimit (w : ℝ) := lindbladLinearControlledOutput (T w) C ρ.mat m
  let XLimit := lindbladLinearControlledTangent (T u) D C ρ.mat m
  have hState : Tendsto (fun n : ℕ => σ n u) atTop (𝓝 (σLimit u)) :=
    ((lindbladLinearControlledOutput_continuous C ρ.mat m).tendsto _).comp
      (continuous_fst.tendsto _ |>.comp hApprox)
  have hTangent : Tendsto X atTop (𝓝 XLimit) :=
    ((lindbladLinearControlledTangent_continuous C ρ.mat m).tendsto _).comp hApprox
  have hXLimit : XLimit = B := by
    have h := lindbladLinearControlledOutput_hasDerivAt
      hT C ρ.mat m
    ext i j
    exact ((controlledEntryCLM i j).hasFDerivAt.comp_hasDerivAt u h).unique (hB i j)
  apply le_of_forall_pos_le_add
  intro ε hε
  apply sld_information_le_of_pointwise_limit (l := (atTop : Filter ℕ))
    (fun n => σ n u) X (σLimit u) B L hL
  · intro i j
    exact ((controlledEntryCLM i j).continuous.tendsto _).comp hState
  · intro i j
    rw [← hXLimit]
    exact ((controlledEntryCLM i j).continuous.tendsto _).comp hTangent
  · filter_upwards [href, hp, hc.eventually (gt_mem_nhds (show b < b + ε by linarith))]
      with n hRef hPos hn
    refine ⟨hPos, ?_⟩
    obtain ⟨Y,M,hY,hM,hbound⟩ := hRef
    have hXY : X n = Y := by
      have h := lindbladLinearControlledOutput_hasDerivAt (hE n) C ρ.mat m
      ext i j
      exact ((controlledEntryCLM i j).hasFDerivAt.comp_hasDerivAt u h).unique (hY i j)
    exact ⟨M, by simpa only [hXY] using hM, hbound.trans hn.le⟩

/-- An eventual bound on the refined Euler information passes to the exact controlled
Lindblad circuit whenever the scalar bounds converge. -/
theorem lindbladLinearControlledEvolution_information_le_of_refined_bounds (H : Mat) (hH : H.IsHermitian)
    (J : K → Mat) (u τ : ℝ) (hτ : 0 ≤ τ) (C : ℕ → QuantumChannel d d)
    (ρ : DensityMatrix d) (m : ℕ) (B L : Mat)
    (hB : ∀ i j, HasDerivAt
      (fun w => lindbladLinearControlledOutput (matrixLindbladEvolution H J w τ) C ρ.mat m i j)
      (B i j) u)
    (hL : IsSLD (lindbladLinearControlledOutput (matrixLindbladEvolution H J u τ) C ρ.mat m) B L)
    {c : ℕ → ℝ} {b : ℝ} (hc : Tendsto c atTop (𝓝 b))
    (href : ∀ᶠ n : ℕ in atTop,
      let output := fun w : ℝ =>
        lindbladLinearControlledOutput (lindbladEulerStep H J w (τ/(n+1)) ^ (n+1)) C ρ.mat m
      ∃ X M : Mat, (∀ i j, HasDerivAt (fun w => output w i j) (X i j) u) ∧
        IsSLD (output u) X M ∧ sldInformation (output u) M ≤ c n) :
    sldInformation
        (lindbladLinearControlledOutput (matrixLindbladEvolution H J u τ) C ρ.mat m) L ≤ b := by
  let E (n : ℕ) (w : ℝ) := lindbladEulerStep H J w (τ / (n+1)) ^ (n+1)
  let T (w : ℝ) := matrixLindbladEvolution H J w τ
  have hApprox : Tendsto (fun n : ℕ => (E n u, deriv (E n) u)) atTop (𝓝 (T u, deriv T u)) := by
    have h := tendsto_lindbladEulerStep_pow_and_frequency_deriv H hH J u hτ
    simpa only [E, T, Function.comp_def, Nat.cast_add, Nat.cast_one] using
      h.comp (tendsto_add_atTop_nat 1)
  apply lindbladLinearControlledOutput_information_le_of_joint_step_limit hApprox
    (fun n => lindbladEulerPowers_hasDerivAt H hH J u (τ/(n+1)) (n+1))
    (lindbladPhysicalPowers_hasDerivAt H J u τ) C ρ m B L hB hL hc ?_ href
  apply Eventually.of_forall
  intro n
  have hδ : 0 ≤ τ / ((n : ℝ) + 1) := by positivity
  have hp := lindbladEulerControlledOutput_posSemidef H hH J u (τ/(n+1)) hδ
    (eulerRefinedControls C n) ρ (m*(n+1))
  simpa only [lindbladEulerControlledOutput_refine, E] using hp

/-- The exact physical semigroup with arbitrary finite fixed controls has the ungauged
Hamiltonian upper bound for its actual SLD information. -/
theorem lindbladLinearControlledEvolution_information_le (H : Mat) (hH : H.IsHermitian)
    (J : K → Mat) (u τ : ℝ) (hτ : 0 ≤ τ) (C : ℕ → QuantumChannel d d)
    (ρ : DensityMatrix d) (m : ℕ) (B L : Mat)
    (hB : ∀ i j, HasDerivAt
      (fun w => lindbladLinearControlledOutput (matrixLindbladEvolution H J w τ) C ρ.mat m i j)
      (B i j) u)
    (hL : IsSLD (lindbladLinearControlledOutput (matrixLindbladEvolution H J u τ) C ρ.mat m) B L) :
    sldInformation
        (lindbladLinearControlledOutput (matrixLindbladEvolution H J u τ) C ρ.mat m) L ≤
      4 * (((m : ℝ) * τ) * ‖H‖)^2 := by
  apply lindbladLinearControlledEvolution_information_le_of_refined_bounds H hH J u τ hτ C ρ m B L
    hB hL tendsto_const_nhds
  apply Eventually.of_forall
  intro n
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hδ : 0 ≤ τ / ((n : ℝ) + 1) := div_nonneg hτ hn.le
  obtain ⟨Y, hY, ⟨M, hM⟩, hbound⟩ :=
    lindbladEulerControlledOutput_information_le H hH J u (τ/(n+1)) hδ
      (eulerRefinedControls C n) ρ (m*(n+1))
  refine ⟨Y, M, ?_, ?_, ?_⟩
  · simpa only [lindbladEulerControlledOutput_refine] using hY
  · simpa only [lindbladEulerControlledOutput_refine] using hM
  · have hScale : ((m*(n+1) : ℕ) : ℝ) * (τ/((n : ℝ)+1)) = (m : ℝ)*τ := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc, mul_comm ((n : ℝ)+1),
        div_mul_cancel₀ _ hn.ne']
    simpa only [lindbladEulerControlledOutput_refine, Nat.cast_add, Nat.cast_one, hScale]
      using hbound M hM

end

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerControlledOutput_refine,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladLinearControlledOutput_information_le_of_joint_step_limit,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladLinearControlledEvolution_information_le_of_refined_bounds,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladLinearControlledEvolution_information_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
