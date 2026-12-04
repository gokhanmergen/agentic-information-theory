import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringAncilla

/-! A physical recovery that decodes each tag branch, traces out the
probe, and re-encodes the logical tag with the prescribed code vectors. -/

open InfoTheory
open scoped BigOperators InnerProductSpace InnerProduct Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {d : ℕ}

local notation "Probe" => EuclideanSpace ℂ (Fin d)
local notation "Tagged" => Matrix (Fin (2*d)) (Fin (2*d)) ℂ

/-- Kraus matrices for the tagged decode, probe discard, and re-encode. -/
def taggedRecoveryKraus (u : Fin 2 → Probe)
    (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (k : Fin d) : Tagged :=
  Matrix.of fun x y =>
    let p := (finProdFinEquiv (m := 2) (n := d)).symm x
    let q := (finProdFinEquiv (m := 2) (n := d)).symm y
    if p.1 = q.1 then u p.1 p.2 * D p.1 k q.2 else 0

@[simp] theorem taggedRecoveryKraus_apply (u : Fin 2 → Probe)
    (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (k : Fin d)
    (i j : Fin 2) (x y : Fin d) :
    taggedRecoveryKraus u D k (stinespringBlockIndex i x) (stinespringBlockIndex j y) =
      if i = j then u i x * D i k y else 0 := by
  simp only [taggedRecoveryKraus, Matrix.of_apply, stinespringBlockIndex, Equiv.symm_apply_apply]

theorem codeVector_trace (u : Probe) (hu : ‖u‖ = 1) :
    ∑ x : Fin d, star (u x) * u x = 1 := by
  have h : ⟪u,u⟫_ℂ = (1:ℂ) := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
  simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, mul_comm] using h

/-- The tagged decode and re-encode is trace preserving when each
decoding block is isometric and each code vector is normalized. -/
theorem taggedRecoveryKraus_tracePreserving (u : Fin 2 → Probe)
    (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (hD : ∀ i, (D i)ᴴ * D i = 1) :
    (∑ k : Fin d, (taggedRecoveryKraus u D k)ᴴ * taggedRecoveryKraus u D k) = 1 := by
  classical
  let e : Fin 2 × Fin d ≃ Fin (2*d) := finProdFinEquiv
  ext x y
  obtain ⟨⟨i,s⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨j,t⟩, rfl⟩ := e.surjective y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hsum (k : Fin d) : (∑ a : Fin (2*d),
      star (taggedRecoveryKraus u D k a (e (i,s))) * taggedRecoveryKraus u D k a (e (j,t))) =
      if i = j then star (D i k s) * D i k t else 0 := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    let f := taggedRecoveryKraus u D k
    have h (b : Fin 2) (v : Fin d) (c : Fin 2) (w : Fin d) :
        f (e (b,v)) (e (c,w)) = if b = c then u b v * D b k w else 0 :=
      taggedRecoveryKraus_apply u D k b c v w
    change (∑ b, ∑ v, star (f (e (b,v)) (e (i,s))) * f (e (b,v)) (e (j,t))) = _
    simp_rw [h]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst j
        simp only [if_pos, star_mul]
        calc
          _ = (∑ v, star (u i v) * u i v) * (star (D i k s) * D i k t) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro _ _
            ring
          _ = _ := by rw [codeVector_trace _ (hu i), one_mul]
      · simp [hij]
    · intro b _ hb
      simp [hb]
    · simp
  simp only [hsum]
  by_cases hij : i = j
  · subst j
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M s t) (hD i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    simp only [if_pos, h, Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq, true_and]
  · have hh : e (i,s) ≠ e (j,t) := by simpa [Prod.mk.injEq, hij]
    simp [hij, Matrix.one_apply, hh]

/-- A concrete finite CPTP control. The Kraus label is discarded, and
the two orthogonal tag states are retained. -/
def taggedRecoveryControl (u : Fin 2 → Probe)
    (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (hD : ∀ i, (D i)ᴴ * D i = 1) : QuantumChannel (2*d) (2*d) where
  numKraus := d
  kraus := taggedRecoveryKraus u D
  tracePreserving := taggedRecoveryKraus_tracePreserving u D hu hD

/-- The two logical tags encoded as orthogonal probe and tag vectors. -/
def encodedTagMatrix (u : Fin 2 → Probe) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Tagged :=
  Matrix.of fun x y =>
    let p := (finProdFinEquiv (m := 2) (n := d)).symm x
    let q := (finProdFinEquiv (m := 2) (n := d)).symm y
    u p.1 p.2 * ρ p.1 q.1 * star (u q.1 q.2)

@[simp] theorem encodedTagMatrix_apply (u : Fin 2 → Probe) (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) (s t : Fin d) :
    encodedTagMatrix u ρ (stinespringBlockIndex i s) (stinespringBlockIndex j t) =
      u i s * ρ i j * star (u j t) := by
  simp only [encodedTagMatrix, Matrix.of_apply, stinespringBlockIndex, Equiv.symm_apply_apply]

/-- The decoded logical matrix is obtained by taking a partial trace
after the block-diagonal tag decoder. -/
def decodedTagMatrix (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (ρ : Tagged) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ∑ k, ∑ b, ∑ a,
    D i k a * ρ (stinespringBlockIndex i a) (stinespringBlockIndex j b) * star (D j k b)

/-- A unitary tag decoder preserves the trace in each diagonal tag block. -/
theorem decodedTagMatrix_diag (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ)
    (hD : ∀ i, (D i)ᴴ * D i = 1) (P : Tagged) (i : Fin 2) :
    decodedTagMatrix D P i i = ∑ b, P (stinespringBlockIndex i b) (stinespringBlockIndex i b) := by
  classical
  simp only [decodedTagMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  have h (a : Fin d) :
      (∑ k, D i k a * P (stinespringBlockIndex i a) (stinespringBlockIndex i b) * star (D i k b)) =
        P (stinespringBlockIndex i a) (stinespringBlockIndex i b) * ((1 : Matrix (Fin d) (Fin d) ℂ) b a) := by
    have hD' := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M b a) (hD i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hD'
    rw [← hD', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [h, Matrix.one_apply]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

private theorem taggedRecoveryKraus_mul (u : Fin 2 → Probe)
    (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (k : Fin d) (ρ : Tagged)
    (i : Fin 2) (s : Fin d) (y : Fin (2*d)) :
    (taggedRecoveryKraus u D k * ρ) (stinespringBlockIndex i s) y =
      u i s * ∑ b, D i k b * ρ (stinespringBlockIndex i b) y := by
  classical
  let e : Fin 2 × Fin d ≃ Fin (2*d) := finProdFinEquiv
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type]
  have h (j : Fin 2) (b : Fin d) :
      taggedRecoveryKraus u D k (stinespringBlockIndex i s) (e (j,b)) =
        if i = j then u i s * D i k b else 0 :=
    taggedRecoveryKraus_apply u D k i j s b
  simp_rw [h]
  rw [Finset.sum_eq_single i]
  · simp only [if_pos, Finset.mul_sum, mul_assoc, e, stinespringBlockIndex]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Unfolding the CPTP recovery gives the actual decode, partial trace,
and re-encode action on every matrix, including both off-diagonal tags. -/
theorem taggedRecoveryControl_apply (u : Fin 2 → Probe)
    (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (hD : ∀ i, (D i)ᴴ * D i = 1) (ρ : Tagged) :
    (taggedRecoveryControl u D hu hD).applyMat ρ = encodedTagMatrix u (decodedTagMatrix D ρ) := by
  classical
  let e : Fin 2 × Fin d ≃ Fin (2*d) := finProdFinEquiv
  ext x y
  obtain ⟨⟨i,s⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨j,t⟩,rfl⟩ := e.surjective y
  simp only [QuantumChannel.applyMat, taggedRecoveryControl, Matrix.sum_apply]
  change (∑ k : Fin d, (taggedRecoveryKraus u D k * ρ * (taggedRecoveryKraus u D k)ᴴ)
      (stinespringBlockIndex i s) (stinespringBlockIndex j t)) =
    encodedTagMatrix u (decodedTagMatrix D ρ) (stinespringBlockIndex i s) (stinespringBlockIndex j t)
  rw [encodedTagMatrix_apply]
  unfold decodedTagMatrix
  simp only [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type]
  have h (v : Fin 2) (b : Fin d) :
      ((taggedRecoveryKraus u D k)ᴴ) (e (v,b)) (stinespringBlockIndex j t) =
        star (if j = v then u j t * D j k b else 0) := by
    rw [Matrix.conjTranspose_apply]
    exact congrArg star (taggedRecoveryKraus_apply u D k j v t b)
  simp_rw [h, taggedRecoveryKraus_mul]
  rw [Finset.sum_eq_single j]
  · simp only [if_pos, star_mul, Finset.mul_sum, Finset.sum_mul, e, stinespringBlockIndex]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    ring
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

/-- The code-vector projector on the physical probe. -/
def recoveryCodeProjector (u : Probe) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec u.ofLp (star u.ofLp)

/-- Reflection about the code-vector line. It changes the sign of every
orthogonal error branch while fixing the code vector. -/
def recoveryCodeReflection (u : Probe) : Matrix (Fin d) (Fin d) ℂ :=
  (2 : ℂ) • recoveryCodeProjector u - 1

private theorem recoveryCodeProjector_hermitian (u : Probe) :
    (recoveryCodeProjector u)ᴴ = recoveryCodeProjector u := by
  ext i j
  simp [recoveryCodeProjector, Matrix.vecMulVec_apply, mul_comm]

private theorem recoveryCodeProjector_mul_self (u : Probe) (hu : ‖u‖ = 1) :
    recoveryCodeProjector u * recoveryCodeProjector u = recoveryCodeProjector u := by
  ext i j
  simp only [recoveryCodeProjector, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  calc
    _ = u i * (∑ k, star (u k) * u k) * star (u j) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [codeVector_trace u hu, mul_one]

/-- The physical reflection is unitary, including zero components in the
normalized code vector. -/
theorem recoveryCodeReflection_unitary (u : Probe) (hu : ‖u‖ = 1) :
    (recoveryCodeReflection u)ᴴ * recoveryCodeReflection u = 1 := by
  let P := recoveryCodeProjector u
  have hP : Pᴴ = P := recoveryCodeProjector_hermitian u
  have hPP : P * P = P := recoveryCodeProjector_mul_self u hu
  change ((2:ℂ) • P - 1)ᴴ * ((2:ℂ) • P - 1) = 1
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hP, Matrix.conjTranspose_one]
  simp only [star_ofNat, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    hPP, Matrix.mul_one, Matrix.one_mul, smul_smul]
  ext i j
  simp [smul_eq_mul]
  ring

/-- The spin permutation that sends the mirrored branch back to the
unmirrored computational basis. -/
def recoveryProbePermutation (e : Fin d ≃ Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if j = e i then 1 else 0

theorem recoveryProbePermutation_unitary (e : Fin d ≃ Fin d) :
    (recoveryProbePermutation e)ᴴ * recoveryProbePermutation e = 1 := by
  classical
  ext i j
  simp only [recoveryProbePermutation, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro a _ ha
      have nei : i ≠ e a := by
        intro h
        exact ha (e.injective (by simp [h]))
      simp [nei]
    · simp
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro a _
    by_cases hi : i = e a
    · have hj : j ≠ e a := by simpa only [← hi] using Ne.symm hij
      simp [hi,hj]
    · simp [hi]

private def mirroredProbe (e : Fin d ≃ Fin d) (u : Probe) : Probe :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e u

/-- The complementary tag vectors have the intended probe state and its
spin reversal. No additional retained quantum ancilla enters the code. -/
def reflectionRecoveryCode (e : Fin d ≃ Fin d) (u : Probe) (i : Fin 2) : Probe :=
  if i = 0 then u else mirroredProbe e u

/-- The tag-1 decoder undoes the spin permutation and reflects about the
unmirrored code vector. -/
def reflectionRecoveryDecoder (e : Fin d ≃ Fin d) (u : Probe) (i : Fin 2) :
    Matrix (Fin d) (Fin d) ℂ :=
  if i = 0 then 1 else recoveryCodeReflection u * recoveryProbePermutation e

/-- The one-tag-qubit reflection recovery is an admissible fixed CPTP
control on the probe and that tag. -/
def reflectionRecoveryControl (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) :
    QuantumChannel (2*d) (2*d) :=
  taggedRecoveryControl (reflectionRecoveryCode e u) (reflectionRecoveryDecoder e u)
    (fun i => by
      unfold reflectionRecoveryCode mirroredProbe
      split
      · exact hu
      · rw [LinearIsometryEquiv.norm_map, hu])
    (fun i => by
      unfold reflectionRecoveryDecoder
      split
      · simp
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (recoveryCodeReflection u)ᴴ,
          recoveryCodeReflection_unitary u hu, Matrix.one_mul, recoveryProbePermutation_unitary])

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
