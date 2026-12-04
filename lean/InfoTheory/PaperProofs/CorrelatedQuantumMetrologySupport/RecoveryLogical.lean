import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryKraus
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryCoherence
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianProtocol

/-! Identification of the physical tagged recovery with its scalar
logical dephasing coefficient. -/

open InfoTheory
open scoped BigOperators InnerProductSpace InnerProduct Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {d : ℕ} {K : Type} [Fintype K]

local notation "Probe" => EuclideanSpace ℂ (Fin d)

private theorem diagonalDephasingWithAncilla_apply {a : ℕ}
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (P : Matrix (Fin (a*d)) (Fin (a*d)) ℂ) (i j : Fin a) (x y : Fin d) :
    diagonalDephasingWithAncilla h J ω τ P (stinespringBlockIndex i x) (stinespringBlockIndex j y) =
      Complex.exp ((τ : ℂ)*diagonalDephasingGenerator h J ω x y) *
        P (stinespringBlockIndex i x) (stinespringBlockIndex j y) := by
  simp only [diagonalDephasingWithAncilla, stinespringBlockIndex, Equiv.symm_apply_apply,
    Matrix.of_apply, diagonalDephasingStep]

private theorem recoveryGenerator_opposite (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (e : Fin d ≃ Fin d) (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (ω : ℝ) (x y : Fin d) :
    diagonalDephasingGenerator h J ω x (e y) = recoveryPairRate h J ω x y := by
  simp only [diagonalDephasingGenerator, recoveryPairRate, hh, hJ, sub_neg_eq_add]
  push_cast
  ring

private theorem reflectionRecoveryCode_apply_one
    (e : Fin d ≃ Fin d) (u : Probe) (r : Fin d) :
    reflectionRecoveryCode e u 1 (e r) = u r := by
  simp only [reflectionRecoveryCode, one_ne_zero, if_neg]
  change u (e.symm (e r)) = u r
  rw [Equiv.symm_apply_apply]

private theorem reflectionRecoveryDecoder_apply_one
    (e : Fin d ≃ Fin d) (u : Probe) (s r : Fin d) :
    reflectionRecoveryDecoder e u 1 s (e r) = recoveryCodeReflection u s r := by
  have hdec : reflectionRecoveryDecoder e u (1:Fin 2) =
      recoveryCodeReflection u * recoveryProbePermutation e := by
    simp [reflectionRecoveryDecoder]
  rw [hdec, Matrix.mul_apply]
  simp only [recoveryProbePermutation, Matrix.of_apply, Equiv.apply_eq_iff_eq]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private theorem codeReflection_weight (u : Probe) (s r : Fin d) :
    u s * star (u r) * star (recoveryCodeReflection u s r) =
      2 * (Complex.normSq (u s) : ℂ) * (Complex.normSq (u r) : ℂ) -
        if s = r then (Complex.normSq (u s) : ℂ) else 0 := by
  have h (i : Fin d) : u i * star (u i) = (Complex.normSq (u i) : ℂ) := by
    rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    exact Complex.mul_conj' (u i)
  unfold recoveryCodeReflection recoveryCodeProjector
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.one_apply, smul_eq_mul, star_sub, star_mul, star_star, star_ofNat]
  rw [← h, ← h]
  by_cases hs : s = r
  · subst r
    simp only [if_pos, star_one]
    ring
  · simp only [if_neg hs, star_zero, sub_zero]
    ring

/-- On the physical tagged code, the off-diagonal element after exact
dephasing and CPTP recovery is the decoded scalar coherence. -/
theorem reflectionRecovery_decoded_offdiag
    (e : Fin d ≃ Fin d) (u : Probe) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (ω τ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    decodedTagMatrix (reflectionRecoveryDecoder e u)
        (diagonalDephasingWithAncilla h J ω τ (encodedTagMatrix (reflectionRecoveryCode e u) ρ)) 0 1 =
      (ρ 0 1) * recoveredCoherence (fun s => Complex.normSq (u s)) h J ω τ := by
  classical
  let P := diagonalDephasingWithAncilla h J ω τ (encodedTagMatrix (reflectionRecoveryCode e u) ρ)
  have hleft (k b : Fin d) :
      (∑ a, (reflectionRecoveryDecoder e u 0) k a *
        P (stinespringBlockIndex 0 a) (stinespringBlockIndex 1 b) *
          star (reflectionRecoveryDecoder e u 1 k b)) =
       P (stinespringBlockIndex 0 k) (stinespringBlockIndex 1 b) *
          star (reflectionRecoveryDecoder e u 1 k b) := by
    simp only [reflectionRecoveryDecoder, if_pos, Matrix.one_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  have hP (k b : Fin d) :
      P (stinespringBlockIndex 0 k) (stinespringBlockIndex 1 (e b)) =
        Complex.exp ((τ : ℂ)*recoveryPairRate h J ω k b) *
          (u k * ρ 0 1 * star (u b)) := by
    dsimp only [P]
    rw [diagonalDephasingWithAncilla_apply, recoveryGenerator_opposite h J e hh hJ,
      encodedTagMatrix_apply, reflectionRecoveryCode_apply_one]
    rfl
  change (∑ k, ∑ b, ∑ a, reflectionRecoveryDecoder e u 0 k a *
    P (stinespringBlockIndex 0 a) (stinespringBlockIndex 1 b) *
      star (reflectionRecoveryDecoder e u 1 k b)) = _
  simp only [hleft]
  have hsum (k : Fin d) :
      (∑ b, P (stinespringBlockIndex 0 k) (stinespringBlockIndex 1 b) *
           star (reflectionRecoveryDecoder e u 1 k b)) =
        ∑ b, ρ 0 1 * Complex.exp ((τ : ℂ)*recoveryPairRate h J ω k b) *
          (2 * (Complex.normSq (u k) : ℂ) * (Complex.normSq (u b) : ℂ) -
            if k = b then (Complex.normSq (u k) : ℂ) else 0) := by
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro b _
    change _ * _ = _
    rw [hP, reflectionRecoveryDecoder_apply_one, ← codeReflection_weight]
    ring
  simp only [hsum, recoveredCoherence_formula]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro b _
    ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

/-- One logical step of physical dephasing followed by the fixed recovery. -/
def reflectionLogicalStep (e : Fin d ≃ Fin d) (u : Probe) (h : Fin d → ℝ)
    (J : K → Fin d → ℝ) (ω τ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  decodedTagMatrix (reflectionRecoveryDecoder e u)
    (diagonalDephasingWithAncilla h J ω τ (encodedTagMatrix (reflectionRecoveryCode e u) ρ))

private theorem reflectionRecoveryDecoder_isometry
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (i : Fin 2) :
    (reflectionRecoveryDecoder e u i)ᴴ * reflectionRecoveryDecoder e u i = 1 := by
  unfold reflectionRecoveryDecoder
  split
  · simp
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (recoveryCodeReflection u)ᴴ, recoveryCodeReflection_unitary u hu, Matrix.one_mul]
    exact recoveryProbePermutation_unitary e

/-- A recovered logical step preserves the population of each tag. -/
theorem reflectionLogicalStep_diag (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    reflectionLogicalStep e u h J ω τ ρ i i = ρ i i := by
  unfold reflectionLogicalStep
  rw [decodedTagMatrix_diag _ (reflectionRecoveryDecoder_isometry e u hu)]
  have hd (s : Fin d) : diagonalDephasingGenerator h J ω s s = 0 := by simp [diagonalDephasingGenerator]
  simp only [diagonalDephasingWithAncilla_apply, hd, mul_zero, Complex.exp_zero, one_mul,
    encodedTagMatrix_apply]
  have hnorm : ‖reflectionRecoveryCode e u i‖ = 1 := by
    unfold reflectionRecoveryCode
    split
    · exact hu
    · change ‖LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e u‖ = 1
      rw [LinearIsometryEquiv.norm_map, hu]
  have ht := codeVector_trace (reflectionRecoveryCode e u i) hnorm
  calc
    _ = (∑ b, star (reflectionRecoveryCode e u i b) * reflectionRecoveryCode e u i b) * ρ i i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [ht,one_mul]

/-- A physical recovered step on an encoded input produces the encoding
of the logical step. -/
theorem reflectionRecoveryControl_apply_encoded
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ)
    (J : K → Fin d → ℝ) (ω τ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (reflectionRecoveryControl e u hu).applyMat
        (diagonalDephasingWithAncilla h J ω τ (encodedTagMatrix (reflectionRecoveryCode e u) ρ)) =
      encodedTagMatrix (reflectionRecoveryCode e u) (reflectionLogicalStep e u h J ω τ ρ) := by
  unfold reflectionRecoveryControl reflectionLogicalStep
  apply taggedRecoveryControl_apply

/-- On the physical recovered code, repeated equal time slices
multiply the same logical coherence at each use. -/
theorem reflectionLogicalStep_iterate_offdiag
    (e : Fin d ≃ Fin d) (u : Probe) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (ω τ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (m : ℕ) :
    ((reflectionLogicalStep e u h J ω τ)^[m] ρ) 0 1 =
      ρ 0 1 * (recoveredCoherence (fun s => Complex.normSq (u s)) h J ω τ)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have he := reflectionRecovery_decoded_offdiag e u h J hh hJ ω τ
      ((reflectionLogicalStep e u h J ω τ)^[m] ρ)
    change reflectionLogicalStep e u h J ω τ _ 0 1 = _ at he
    rw [he,ih,mul_assoc]

/-- The encoded physical steps realize the logical iteration for every
finite number of equal recovery cycles. -/
theorem reflectionRecoveryControl_iterate_encoded
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ)
    (J : K → Fin d → ℝ) (ω τ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (m : ℕ) :
    (((reflectionRecoveryControl e u hu).applyMat ∘ diagonalDephasingWithAncilla h J ω τ)^[m]
      (encodedTagMatrix (reflectionRecoveryCode e u) ρ)) =
      encodedTagMatrix (reflectionRecoveryCode e u) ((reflectionLogicalStep e u h J ω τ)^[m] ρ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact reflectionRecoveryControl_apply_encoded e u hu h J ω τ _

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
