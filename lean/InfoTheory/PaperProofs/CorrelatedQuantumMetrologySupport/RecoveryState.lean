import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryRamsey
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryDecode
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDChannel

/-! Physical density paths for the one-tag recovery and its logical
Ramsey readout. -/

open InfoTheory ContinuousLinearMap Filter
open scoped BigOperators InnerProductSpace InnerProduct Matrix ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {d a : ℕ} {K : Type} [Fintype K]

local notation "Probe" => EuclideanSpace ℂ (Fin d)
local notation "Tagged" => Matrix (Fin (2*d)) (Fin (2*d)) ℂ

/-- The exact commuting dephasing step is a density-matrix map on the
physical probe and fixed noiseless ancilla. -/
def diagonalDephasingDensityWithAncilla (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (ω τ : ℝ) (hτ : 0 ≤ τ) (ρ : DensityMatrix (a*d)) : DensityMatrix (a*d) :=
  let V := stinespringAncillaIsometry a (gaugedGaussianRows h J τ ω ω 0)
  let ψ := stinespringLift V (squareRootPurification ρ)
  purificationMarginal ψ (by rw [LinearIsometry.norm_map, norm_squareRootPurification])

@[simp] theorem diagonalDephasingDensityWithAncilla_mat (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (ω τ : ℝ) (hτ : 0 ≤ τ) (ρ : DensityMatrix (a*d)) :
    (diagonalDephasingDensityWithAncilla h J ω τ hτ ρ).mat =
      diagonalDephasingWithAncilla h J ω τ ρ.mat := by
  change purificationCross
    (stinespringLift (stinespringAncillaIsometry a (gaugedGaussianRows h J τ ω ω 0)) (squareRootPurification ρ))
    (stinespringLift (stinespringAncillaIsometry a (gaugedGaussianRows h J τ ω ω 0)) (squareRootPurification ρ)) = _
  rw [stinespringLift_cross, squareRootPurification_cross, stinespringAncilla_marginalMap,
    gaugedGaussianRows_channelWithAncilla h J τ ω ω hτ]

/-- Both vectors of the tagged recovery code have unit norm. -/
theorem reflectionRecoveryCode_norm (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (i : Fin 2) :
    ‖reflectionRecoveryCode e u i‖ = 1 := by
  unfold reflectionRecoveryCode
  split
  · exact hu
  · change ‖LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e u‖ = 1
    rw [LinearIsometryEquiv.norm_map, hu]

/-- Each conditional tag decoder is isometric on the probe. -/
theorem reflectionRecoveryDecoder_isometry' (e : Fin d ≃ Fin d)
    (u : Probe) (hu : ‖u‖ = 1) (i : Fin 2) :
    (reflectionRecoveryDecoder e u i)ᴴ * reflectionRecoveryDecoder e u i = 1 := by
  unfold reflectionRecoveryDecoder
  split
  · simp
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (recoveryCodeReflection u)ᴴ, recoveryCodeReflection_unitary u hu, Matrix.one_mul]
    exact recoveryProbePermutation_unitary e

private def taggedInitialDensity (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (ρ : DensityMatrix 2) : DensityMatrix (2*d) :=
  InfoTheory.Bridge.applyDensity (taggedEncoderChannel _ (reflectionRecoveryCode_norm e u hu)) ρ

/-- One exact finite logical step is a density matrix. This follows from
the physical encoding, dephasing, and tag readout channels. -/
def reflectionLogicalDensityStep (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ) (hτ : 0 ≤ τ) (ρ : DensityMatrix 2) :
    DensityMatrix 2 :=
  InfoTheory.Bridge.applyDensity
    (taggedDecoderChannel _ (reflectionRecoveryDecoder_isometry' e u hu))
    (diagonalDephasingDensityWithAncilla h J ω τ hτ (taggedInitialDensity e u hu ρ))

@[simp] theorem reflectionLogicalDensityStep_mat
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (ω τ : ℝ) (hτ : 0 ≤ τ) (ρ : DensityMatrix 2) :
    (reflectionLogicalDensityStep e u hu h J ω τ hτ ρ).mat =
      reflectionLogicalStep e u h J ω τ ρ.mat := by
  unfold reflectionLogicalDensityStep taggedInitialDensity
  simp only [InfoTheory.Bridge.applyDensity, diagonalDephasingDensityWithAncilla_mat, taggedEncoderChannel_apply,
    taggedDecoderChannel_apply, reflectionLogicalStep]

/-- The positive-eigenvalue Ramsey preparation on the logical qubit. -/
def initialRamseyDensity : DensityMatrix 2 where
  mat := ramseyState 1
  posSemidef := by
    let v : Fin 2 → ℂ := fun _ => (Real.sqrt (1/2 : ℝ) : ℂ)
    have hv : Matrix.vecMulVec v (star v) = ramseyState 1 := by
      have hr : Real.sqrt (1/2 : ℝ) ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
      have hc : ((Real.sqrt (1/2 : ℝ) : ℂ))^2 = 1/2 := by
        simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
          using congrArg Complex.ofReal hr
      ext i j
      calc
        _ = (1/2 : ℂ) := by
          simp only [Matrix.vecMulVec_apply, Pi.star_apply, v, Complex.star_def, Complex.conj_ofReal,
            ← pow_two, hc]
        _ = _ := by fin_cases i <;> fin_cases j <;> norm_num [ramseyState]
    rw [← hv]
    exact Matrix.posSemidef_vecMulVec_self_star v
  trace_one := by simp [ramseyState, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num

private theorem logicalDensity_iterate_mat
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (ω τ : ℝ) (hτ : 0 ≤ τ) (m : ℕ) (ρ : DensityMatrix 2) :
    ((reflectionLogicalDensityStep e u hu h J ω τ hτ)^[m] ρ).mat =
      (reflectionLogicalStep e u h J ω τ)^[m] ρ.mat := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', reflectionLogicalDensityStep_mat, ih,
      Function.iterate_succ_apply']

private theorem reflectionLogicalStep_iterate_diag
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (ω τ : ℝ) (m : ℕ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    ((reflectionLogicalStep e u h J ω τ)^[m] ρ) i i = ρ i i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', reflectionLogicalStep_diag e u hu, ih]

/-- The finite decoded Ramsey family has exactly the scalar multiplier
of the iterated physical recovery and is a valid density path. -/
theorem reflectionLogicalDensityStep_iterate_ramsey
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (ω τ : ℝ) (hτ : 0 ≤ τ) (m : ℕ) :
    ((reflectionLogicalDensityStep e u hu h J ω τ hτ)^[m] initialRamseyDensity).mat =
      ramseyState (recoveredCoherence (fun s => Complex.normSq (u s)) h J ω τ ^ m) := by
  let ρ := (reflectionLogicalDensityStep e u hu h J ω τ hτ)^[m] initialRamseyDensity
  let z := recoveredCoherence (fun s => Complex.normSq (u s)) h J ω τ ^ m
  have hdiag (i : Fin 2) : ρ.mat i i = 1/2 := by
    dsimp only [ρ]
    rw [logicalDensity_iterate_mat,reflectionLogicalStep_iterate_diag e u hu]
    fin_cases i <;> rfl
  have hoff : ρ.mat 0 1 = z/2 := by
    dsimp only [ρ]
    rw [logicalDensity_iterate_mat,reflectionLogicalStep_iterate_offdiag e u h J hh hJ]
    change (1/2 : ℂ) * z = z/2
    ring
  have hHerm := ρ.posSemidef.isHermitian
  have hswap : ρ.mat 1 0 = star (ρ.mat 0 1) := by
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hHerm.eq
    exact he.symm
  change ρ.mat = ramseyState z
  ext i j
  fin_cases i <;> fin_cases j
  · exact hdiag 0
  · exact hoff
  · change ρ.mat 1 0 = star z / 2
    rw [hswap,hoff,star_div₀,star_ofNat]
  · exact hdiag 1

/-- The finite physical logical Ramsey states obey the exact SLD lower
bound in the limit of arbitrarily frequent recovery. -/
theorem reflectionLogicalRamsey_lower_of_uniform_info_bound
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (ω t : ℝ) (ht : 0 < t) (c : ℝ)
    (hc : ∀ᶠ m : ℕ in Filter.atTop,
      let f := fun v => recoveredCoherence (fun s => Complex.normSq (u s)) h J v (t/m)^m
      ∃ L, IsSLD (ramseyState (f ω)) (scalarRamseyTangent (deriv f ω)) L ∧
        sldInformation (ramseyState (f ω)) L ≤ c) :
    let Ω := ∑ s, Complex.normSq (u s) * h s
    let Γ := ∑ k, (∑ s, Complex.normSq (u s) * J k s)^2
    4*Ω^2*t^2*Real.exp (-4*Γ*t) ≤ c := by
  have hp : ∑ s, Complex.normSq (u s) = 1 := by
    simp only [Complex.normSq_eq_norm_sq, ← EuclideanSpace.norm_sq_eq, hu, one_pow]
  apply recoveredRamsey_lower_of_uniform_bound _ h J ω t hp ht c
  apply hc.mono
  intro m hm
  refine ⟨?_,hm⟩
  rw [← reflectionLogicalDensityStep_iterate_ramsey e u hu h J hh hJ ω (t/m) (by positivity) m]
  exact ((reflectionLogicalDensityStep e u hu h J ω (t/m) (by positivity))^[m] initialRamseyDensity).posSemidef

/-- The retained physical state before the last recovery or decoding,
after n+1 interactions and n intermediate recoveries. -/
def reflectionPhysicalRamseyPath (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (ω : ℝ) :
    DensityMatrix (2*d) :=
  let τ := t / (n+1 : ℕ)
  let hτ : 0 ≤ τ := by positivity
  let logical := (reflectionLogicalDensityStep e u hu h J ω τ hτ)^[n] initialRamseyDensity
  diagonalDephasingDensityWithAncilla h J ω τ hτ (taggedInitialDensity e u hu logical)

/-- The last physical tag readout produces the exact finite logical
Ramsey state. Earlier tag recoveries preserve the encoded logical cycle. -/
theorem reflectionPhysicalRamseyPath_decoded
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (ω : ℝ) :
    (taggedDecoderChannel _ (reflectionRecoveryDecoder_isometry' e u hu)).applyMat
      (reflectionPhysicalRamseyPath e u hu h J t ht n ω).mat =
      ramseyState (recoveredCoherence (fun s => Complex.normSq (u s)) h J ω (t/(n+1:ℕ))^(n+1)) := by
  have hτ : 0 ≤ t/(n+1:ℕ) := by positivity
  let τ := t/(n+1:ℕ)
  change (reflectionLogicalDensityStep e u hu h J ω τ hτ
      (((reflectionLogicalDensityStep e u hu h J ω τ hτ)^[n]) initialRamseyDensity)).mat = _
  simpa only [Function.iterate_succ_apply'] using
    reflectionLogicalDensityStep_iterate_ramsey e u hu h J hh hJ ω τ hτ (n+1)

private theorem diagonalFrequency_hasDerivAt {S : Type*} (h : S → ℝ) (J : K → S → ℝ)
    (τ ω : ℝ) (i j : S) :
    ∃ b : ℂ, HasDerivAt (fun s => Complex.exp ((τ : ℂ) * diagonalDephasingGenerator h J s i j)) b ω := by
  have h₁ : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 ω := (hasDerivAt_id ω).ofReal_comp
  unfold diagonalDephasingGenerator
  exact ⟨_, (((h₁.const_mul (-Complex.I)).mul_const ((h i-h j : ℝ) : ℂ)).sub_const
    ((1/2:ℂ) * ((∑ k, (J k i-J k j)^2 : ℝ) : ℂ)) |>.const_mul (τ : ℂ)).cexp⟩

/-- The actual retained pre-readout state has a two-sided entrywise
frequency derivative at each finite subdivision count. -/
theorem reflectionPhysicalRamseyPath_hasDerivAt
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (ω : ℝ) :
    ∃ A : Tagged, ∀ i j, HasDerivAt (fun s => (reflectionPhysicalRamseyPath e u hu h J t ht n s).mat i j)
      (A i j) ω := by
  classical
  let τ := t/(n+1:ℕ)
  have hτ : 0 ≤ τ := by positivity
  let f := fun s => recoveredCoherence (fun w => Complex.normSq (u w)) h J s τ ^ n
  have hdiff : DifferentiableAt ℝ f ω := by
    exact ((recoveredCoherence_hasDerivAt_frequency _ h J ω τ).pow n).differentiableAt
  have hf := ramseyState_hasDerivAt hdiff.hasDerivAt
  have ha (i j : Fin (2*d)) : ∃ b, HasDerivAt
      (fun s => (reflectionPhysicalRamseyPath e u hu h J t ht n s).mat i j) b ω := by
    obtain ⟨⟨r,i⟩,rfl⟩ := (finProdFinEquiv (m := 2) (n := d)).surjective i
    obtain ⟨⟨q,j⟩,rfl⟩ := (finProdFinEquiv (m := 2) (n := d)).surjective j
    obtain ⟨b,hb⟩ := diagonalFrequency_hasDerivAt h J τ ω i j
    let v := reflectionRecoveryCode e u
    have he (s : ℝ) : (reflectionPhysicalRamseyPath e u hu h J t ht n s).mat
        (stinespringBlockIndex r i) (stinespringBlockIndex q j) =
        Complex.exp ((τ : ℂ) * diagonalDephasingGenerator h J s i j) *
          (v r i * ramseyState (f s) r q * star (v q j)) := by
      unfold reflectionPhysicalRamseyPath
      simp only [diagonalDephasingDensityWithAncilla_mat, taggedInitialDensity, Bridge.applyDensity,
        taggedEncoderChannel_apply, diagonalDephasingWithAncilla_apply,
        reflectionLogicalDensityStep_iterate_ramsey e u hu h J hh hJ, encodedTagMatrix_apply, v, f, τ]
    change ∃ b, HasDerivAt (fun s => (reflectionPhysicalRamseyPath e u hu h J t ht n s).mat
      (stinespringBlockIndex r i) (stinespringBlockIndex q j)) b ω
    simp_rw [he]
    exact ⟨_, hb.mul (((hf r q).const_mul (v r i)).mul_const (star (v q j)))⟩
  choose fA hfA using ha
  exact ⟨Matrix.of fA,hfA⟩

/-- The pre-readout path is the output of the physical channel repeated
n+1 times, with the same fixed recovery applied between consecutive uses. -/
theorem reflectionPhysicalRamseyPath_mat
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (ω : ℝ) :
    let Φ := diagonalDephasingWithAncilla (a := 2) h J ω (t/(n+1:ℕ))
    (reflectionPhysicalRamseyPath e u hu h J t ht n ω).mat =
      Φ ((((reflectionRecoveryControl e u hu).applyMat ∘ Φ)^[n])
        (encodedTagMatrix (reflectionRecoveryCode e u) (ramseyState 1))) := by
  dsimp only [reflectionPhysicalRamseyPath]
  rw [diagonalDephasingDensityWithAncilla_mat, reflectionRecoveryControl_iterate_encoded]
  simp only [taggedInitialDensity, Bridge.applyDensity, taggedEncoderChannel_apply, logicalDensity_iterate_mat]
  rfl

/-- Any bound on the retained physical output information for all equal
subdivision counts bounds the exact limiting Ramsey coefficient. -/
theorem reflectionPhysicalRamsey_lower_of_uniform_info_bound
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (ω t : ℝ) (ht : 0 < t) (c : ℝ)
    (hc : ∀ n A L,
      (∀ i j, HasDerivAt (fun s => (reflectionPhysicalRamseyPath e u hu h J t ht.le n s).mat i j)
        (A i j) ω) →
      IsSLD (reflectionPhysicalRamseyPath e u hu h J t ht.le n ω).mat A L →
      sldInformation (reflectionPhysicalRamseyPath e u hu h J t ht.le n ω).mat L ≤ c) :
    let Ω := ∑ s, Complex.normSq (u s) * h s
    let Γ := ∑ k, (∑ s, Complex.normSq (u s) * J k s)^2
    4*Ω^2*t^2*Real.exp (-4*Γ*t) ≤ c := by
  apply reflectionLogicalRamsey_lower_of_uniform_info_bound e u hu h J hh hJ ω t ht c
  apply Filter.eventually_atTop.2
  refine ⟨1,?_⟩
  intro m hm
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = n+1 := ⟨m-1,by omega⟩
  let path := reflectionPhysicalRamseyPath e u hu h J t ht.le n
  let N := taggedDecoderChannel _ (reflectionRecoveryDecoder_isometry' e u hu)
  let f := fun s => recoveredCoherence (fun w => Complex.normSq (u w)) h J s (t/(n+1:ℕ))^(n+1)
  obtain ⟨A,hA⟩ := reflectionPhysicalRamseyPath_hasDerivAt e u hu h J hh hJ t ht.le n ω
  obtain ⟨L,M,hL,hM,hle⟩ := sld_information_le_of_kraus_density_path N path ω A hA
  have hstate (s : ℝ) : N.applyMat (path s).mat = ramseyState (f s) :=
    reflectionPhysicalRamseyPath_decoded e u hu h J hh hJ t ht.le n s
  have hdiff : DifferentiableAt ℝ f ω :=
    ((recoveredCoherence_hasDerivAt_frequency _ h J ω (t/(n+1:ℕ))).pow (n+1)).differentiableAt
  have htan : N.applyMat A = scalarRamseyTangent (deriv f ω) := by
    ext i j
    have h := kraus_density_path_hasDerivAt N path ω A hA i j
    simp_rw [hstate] at h
    exact h.unique (ramseyState_hasDerivAt hdiff.hasDerivAt i j)
  rw [hstate,htan] at hM
  rw [hstate] at hle
  exact ⟨M,hM,hle.trans (hc n A L hA hL)⟩

/-- Fixed reflection controls up to the final interaction, followed by
identity. The output is the unmodified state available for readout. -/
theorem reflectionPhysicalRamseyPath_eq_controlledOutput
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (ω : ℝ) :
    let C (j : ℕ) := if j < n then reflectionRecoveryControl e u hu else Bridge.idQuantumChannel (2*d)
    let ρ := taggedInitialDensity e u hu initialRamseyDensity
    (reflectionPhysicalRamseyPath e u hu h J t ht n ω).mat =
      diagonalControlledOutput h J ω (t/(n+1:ℕ)) C ρ (n+1) := by
  dsimp only
  let step := diagonalDephasingWithAncilla (a := 2) h J ω (t/(n+1:ℕ))
  let C (j : ℕ) := if j < n then reflectionRecoveryControl e u hu else Bridge.idQuantumChannel (2*d)
  let ρ := taggedInitialDensity e u hu initialRamseyDensity
  have hc (k : ℕ) (hk : k ≤ n) :
      diagonalControlledOutput h J ω (t/(n+1:ℕ)) C ρ k =
      (((reflectionRecoveryControl e u hu).applyMat ∘ step)^[k]) ρ.mat := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [diagonalControlledOutput, ih (Nat.le_of_succ_le hk), Function.iterate_succ_apply']
      simp only [C, if_pos (show k < n by omega), Function.comp_apply, step]
  change _ = diagonalControlledOutput h J ω (t/(n+1:ℕ)) C ρ (n+1)
  rw [diagonalControlledOutput, hc n le_rfl]
  simp only [C, lt_irrefl, if_false, Bridge.idQuantumChannel_applyMat]
  rw [reflectionPhysicalRamseyPath_mat]
  simp only [ρ, taggedInitialDensity, Bridge.applyDensity, taggedEncoderChannel_apply,
    initialRamseyDensity, step]

/-- The SLD information values of all equal subdivisions, all fixed
intermediate CPTP controls and all input states with finite retained
noiseless ancillas on the same probe. -/
def dephasingAdaptiveInformationValues (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω t : ℝ) : Set ℝ :=
  {v | ∃ (a m : ℕ), 0 < m ∧
    ∃ (C : ℕ → QuantumChannel (a*d) (a*d)) (ρ : DensityMatrix (a*d))
      (B L : Matrix (Fin (a*d)) (Fin (a*d)) ℂ),
       let output := fun s => diagonalControlledOutput h J s (t/m) C ρ m
       C (m-1) = Bridge.idQuantumChannel (a*d) ∧
       (∀ i j, HasDerivAt (fun s => output s i j) (B i j) ω) ∧
       IsSLD (output ω) B L ∧ v = sldInformation (output ω) L}

/-- Every allowed equal-step dephasing protocol is bounded by the
zero-gauge information estimate at the same total time. -/
theorem dephasingAdaptiveInformationValues_bddAbove
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω t : ℝ) (ht : 0 ≤ t) :
    BddAbove (dephasingAdaptiveInformationValues h J ω t) := by
  refine ⟨(2*t*‖shiftedSignalOperator h J 0‖)^2,?_⟩
  intro v hv
  obtain ⟨a,m,hm,C,ρ,B,L,_,hB,hL,rfl⟩ := hv
  let output := fun s => diagonalControlledOutput h J s (t/m) C ρ m
  have hτ : 0 ≤ t / (m:ℝ) := by positivity
  obtain ⟨B',hB',_,hb⟩ := diagonalControlledOutput_information_le h J (t/m) ω hτ 0 C ρ m
  have hsame : B' = B := by
    ext i j
    exact (hB' i j).unique (hB i j)
  subst B'
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hmt : (m : ℝ) * (t/m) = t := by field_simp
  simpa only [hmt, Pi.zero_apply, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_const_zero,
    mul_zero, Real.sqrt_zero, zero_add] using hb L hL

/-- The exact Ramsey coefficient is an operational QFI lower bound for
the commuting model with finite retained ancillas and fixed controls. -/
theorem reflectionPhysicalRamsey_le_adaptiveSup
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (ω t : ℝ) (ht : 0 < t) :
    let Ω := ∑ s, Complex.normSq (u s) * h s
    let Γ := ∑ k, (∑ s, Complex.normSq (u s) * J k s)^2
    4*Ω^2*t^2*Real.exp (-4*Γ*t) ≤ sSup (dephasingAdaptiveInformationValues h J ω t) := by
  have hb := dephasingAdaptiveInformationValues_bddAbove h J ω t ht.le
  apply reflectionPhysicalRamsey_lower_of_uniform_info_bound e u hu h J hh hJ ω t ht
  intro n B L hB hL
  apply le_csSup hb
  let C (j : ℕ) := if j < n then reflectionRecoveryControl e u hu else Bridge.idQuantumChannel (2*d)
  let ρ := taggedInitialDensity e u hu initialRamseyDensity
  have he (s : ℝ) : (reflectionPhysicalRamseyPath e u hu h J t ht.le n s).mat =
      diagonalControlledOutput h J s (t/(n+1:ℕ)) C ρ (n+1) :=
    reflectionPhysicalRamseyPath_eq_controlledOutput e u hu h J t ht.le n s
  simp only [he] at hB hL ⊢
  exact ⟨2,n+1,by omega,C,ρ,B,L,by simp [C],hB,hL,rfl⟩

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
