import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryMemory

/-! Lifting the single-tag recovery to a selected qubit of the logical
memory. Matrix blocks indexed by spectator row and column retain all
coherences, including entangled input states. -/

open InfoTheory
open scoped Matrix InnerProductSpace BigOperators

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {a d : ℕ} {K : Type} [Fintype K]

local notation "Probe" => EuclideanSpace ℂ (Fin d)
local notation "Logical(" a ")" => Matrix (Fin (a*2)) (Fin (a*2)) ℂ
local notation "Physical(" a "," d ")" => Matrix (Fin ((a*2)*d)) (Fin ((a*2)*d)) ℂ

private def spectatorBlock {k : ℕ} (R : Matrix (Fin (a*k)) (Fin (a*k)) ℂ) (r s : Fin a) :
    Matrix (Fin k) (Fin k) ℂ := R.submatrix (stinespringBlockIndex r) (stinespringBlockIndex s)

private def spectatorTaggedBlock (R : Physical(a,d)) (r s : Fin a) : Matrix (Fin (2*d)) (Fin (2*d)) ℂ :=
  spectatorBlock (Matrix.reindex (nestAncillaFinEquiv a 2 d).symm (nestAncillaFinEquiv a 2 d).symm R) r s

private theorem reindex_physical_apply
    (R : Matrix (Fin (a*(2*d))) (Fin (a*(2*d))) ℂ) (r s : Fin a) (u v : Fin 2) (x y : Fin d) :
    Matrix.reindex (nestAncillaFinEquiv a 2 d) (nestAncillaFinEquiv a 2 d) R
      (stinespringBlockIndex (stinespringBlockIndex r u) x)
      (stinespringBlockIndex (stinespringBlockIndex s v) y) =
      R (stinespringBlockIndex r (stinespringBlockIndex u x))
        (stinespringBlockIndex s (stinespringBlockIndex v y)) := by
  have he (j : Fin a) (k : Fin 2) (i : Fin d) : nestAncillaFinEquiv a 2 d
      (stinespringBlockIndex j (stinespringBlockIndex k i)) =
      stinespringBlockIndex (stinespringBlockIndex j k) i := by
    simp [nestAncillaFinEquiv,nestAncillaEquiv,stinespringBlockIndex]
  rw [← he r u x,← he s v y]
  simp [Matrix.reindex_apply]

private theorem physical_spectatorTaggedBlock (R : Physical(a,d))
    (r s : Fin a) (u v : Fin 2) (x y : Fin d) :
    spectatorTaggedBlock R r s (stinespringBlockIndex u x) (stinespringBlockIndex v y) =
      R (stinespringBlockIndex (stinespringBlockIndex r u) x)
        (stinespringBlockIndex (stinespringBlockIndex s v) y) := by
  have he (j : Fin a) (k : Fin 2) (i : Fin d) : nestAncillaFinEquiv a 2 d
      (stinespringBlockIndex j (stinespringBlockIndex k i)) =
      stinespringBlockIndex (stinespringBlockIndex j k) i := by
    simp [nestAncillaFinEquiv,nestAncillaEquiv,stinespringBlockIndex]
  simp only [spectatorTaggedBlock,spectatorBlock,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_symm,he]

/-- The one-tag encoder tensored with the identity on every spectator
qubit, using the physical ancilla-first grouping. -/
def reflectionMemoryEncoder (a : ℕ) (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) :
    QuantumChannel (a*2) ((a*2)*d) :=
  reindexFixedChannel (controlWithSpectators a (taggedEncoderChannel _ (reflectionRecoveryCode_norm e u hu)))
    (Equiv.refl _) (nestAncillaFinEquiv a 2 d)

/-- The reflection tag decoder on the selected logical slot, preserving
all off-diagonal matrix elements of the spectator memory. -/
def reflectionMemoryDecoder (a : ℕ) (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) :
    QuantumChannel ((a*2)*d) (a*2) :=
  reindexFixedChannel (controlWithSpectators a (taggedDecoderChannel _ (reflectionRecoveryDecoder_isometry' e u hu)))
    (nestAncillaFinEquiv a 2 d) (Equiv.refl _)

private theorem reflectionMemoryEncoder_block (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (ρ : Logical(a)) (r s : Fin a) :
    spectatorTaggedBlock ((reflectionMemoryEncoder a e u hu).applyMat ρ) r s =
      encodedTagMatrix (reflectionRecoveryCode e u) (spectatorBlock ρ r s) := by
  have he := reindexFixedChannel_apply (controlWithSpectators a
    (taggedEncoderChannel _ (reflectionRecoveryCode_norm e u hu)))
      (Equiv.refl _) (nestAncillaFinEquiv a 2 d) ρ
  change (reflectionMemoryEncoder a e u hu).applyMat ρ = _ at he
  rw [he]
  ext x y
  simp only [spectatorTaggedBlock,spectatorBlock,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_symm,Equiv.symm_apply_apply, controlWithSpectators_apply_blocks,taggedEncoderChannel_apply]

private theorem reflectionMemoryDecoder_block (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (ρ : Physical(a,d)) (r s : Fin a) :
    spectatorBlock ((reflectionMemoryDecoder a e u hu).applyMat ρ) r s =
      decodedTagMatrix (reflectionRecoveryDecoder e u) (spectatorTaggedBlock ρ r s) := by
  let f := nestAncillaFinEquiv a 2 d
  have R : Matrix.reindex f f (Matrix.reindex f.symm f.symm ρ) = ρ := by
    ext x y; simp [Matrix.reindex_apply]
  have he := reindexFixedChannel_apply (controlWithSpectators a
    (taggedDecoderChannel _ (reflectionRecoveryDecoder_isometry' e u hu))) f (Equiv.refl _)
      (Matrix.reindex f.symm f.symm ρ)
  rw [R] at he
  change (reflectionMemoryDecoder a e u hu).applyMat ρ = _ at he
  rw [he]
  ext x y
  change (controlWithSpectators a _).applyMat _ (stinespringBlockIndex r x) (stinespringBlockIndex s y) = _
  rw [controlWithSpectators_apply_blocks,taggedDecoderChannel_apply]
  rfl

private theorem dephasing_spectatorTaggedBlock (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (ρ : Physical(a,d)) (r s : Fin a) :
    spectatorTaggedBlock (diagonalDephasingWithAncilla h J ω τ ρ) r s =
      diagonalDephasingWithAncilla h J ω τ (spectatorTaggedBlock ρ r s) := by
  ext x y
  obtain ⟨⟨u,x⟩,rfl⟩ := (finProdFinEquiv (m := 2) (n := d)).surjective x
  obtain ⟨⟨v,y⟩,rfl⟩ := (finProdFinEquiv (m := 2) (n := d)).surjective y
  change spectatorTaggedBlock (diagonalDephasingWithAncilla h J ω τ ρ) r s
    (stinespringBlockIndex u x) (stinespringBlockIndex v y) =
    diagonalDephasingWithAncilla h J ω τ (spectatorTaggedBlock ρ r s)
      (stinespringBlockIndex u x) (stinespringBlockIndex v y)
  rw [physical_spectatorTaggedBlock,diagonalDephasingWithAncilla_apply,diagonalDephasingWithAncilla_apply,
    physical_spectatorTaggedBlock]

/-- One selected entangled-memory step, defined as physical encoding,
dephasing and decoding of the active slot. -/
def reflectionEntangledMemoryStep (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ) (ρ : Logical(a)) : Logical(a) :=
  (reflectionMemoryDecoder a e u hu).applyMat
      (diagonalDephasingWithAncilla h J ω τ ((reflectionMemoryEncoder a e u hu).applyMat ρ))

/-- Each spectator matrix block undergoes exactly the same active
logical Ramsey step. The two spectator indices are independent. -/
theorem reflectionEntangledMemoryStep_block (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ) (ρ : Logical(a)) (r s : Fin a) :
    spectatorBlock (reflectionEntangledMemoryStep e u hu h J ω τ ρ) r s =
      reflectionLogicalStep e u h J ω τ (spectatorBlock ρ r s) := by
  unfold reflectionEntangledMemoryStep reflectionLogicalStep
  rw [reflectionMemoryDecoder_block,dephasing_spectatorTaggedBlock,reflectionMemoryEncoder_block]

private theorem applyFixedChannel_conjTranspose {p q : ℕ} (N : QuantumChannel p q)
    (ρ : Matrix (Fin p) (Fin p) ℂ) : (N.applyMat ρ)ᴴ = N.applyMat ρᴴ := by
  simp only [QuantumChannel.applyMat, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem diagonalDephasingWithAncilla_conjTranspose
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ) (ρ : Matrix (Fin (a*d)) (Fin (a*d)) ℂ) :
    (diagonalDephasingWithAncilla h J ω τ ρ)ᴴ = diagonalDephasingWithAncilla h J ω τ ρᴴ := by
  have hJ (i j : Fin d) : ∑ k, (J k i-J k j)^2 = ∑ k, (J k j-J k i)^2 := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hg (i j : Fin d) : star (diagonalDephasingGenerator h J ω j i) =
      diagonalDephasingGenerator h J ω i j := by
    unfold diagonalDephasingGenerator
    simp only [star_sub,star_mul,star_neg,Complex.star_def,map_neg,Complex.conj_I,
      Complex.conj_ofReal,map_div₀, map_one, map_ofNat,hJ j i]
    push_cast
    ring
  ext x y
  rcases (finProdFinEquiv (m := a) (n := d)).surjective x with ⟨⟨r,i⟩,rfl⟩
  rcases (finProdFinEquiv (m := a) (n := d)).surjective y with ⟨⟨s,j⟩,rfl⟩
  change star (diagonalDephasingWithAncilla h J ω τ ρ
    (stinespringBlockIndex s j) (stinespringBlockIndex r i)) =
    diagonalDephasingWithAncilla h J ω τ ρᴴ (stinespringBlockIndex r i) (stinespringBlockIndex s j)
  rw [diagonalDephasingWithAncilla_apply,diagonalDephasingWithAncilla_apply]
  simp only [star_mul,Matrix.conjTranspose_apply,Complex.star_def, ← Complex.exp_conj, map_mul,Complex.conj_ofReal]
  rw [mul_comm ((starRingEnd ℂ) (ρ (stinespringBlockIndex s j) (stinespringBlockIndex r i)))]
  exact congrArg (fun z => Complex.exp ((τ:ℂ)*z)*star (ρ (stinespringBlockIndex s j) (stinespringBlockIndex r i))) (hg i j)

private theorem reflectionLogicalStep_conjTranspose (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (reflectionLogicalStep e u h J ω τ ρ)ᴴ = reflectionLogicalStep e u h J ω τ ρᴴ := by
  unfold reflectionLogicalStep
  rw [← taggedDecoderChannel_apply _ (reflectionRecoveryDecoder_isometry' e u hu),
    ← taggedDecoderChannel_apply _ (reflectionRecoveryDecoder_isometry' e u hu),
    ← taggedEncoderChannel_apply _ (reflectionRecoveryCode_norm e u hu),
    ← taggedEncoderChannel_apply _ (reflectionRecoveryCode_norm e u hu), applyFixedChannel_conjTranspose,
    diagonalDephasingWithAncilla_conjTranspose, applyFixedChannel_conjTranspose]

/-- A selected-slot multiplier at a pair of tag indices. -/
def recoveryTagMultiplier (z : ℂ) (i j : Fin 2) : ℂ :=
  if i=j then 1 else if i=0 then z else star z

private theorem reflectionLogicalStep_apply_multiplier
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s) (ω τ : ℝ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    reflectionLogicalStep e u h J ω τ ρ i j = ρ i j *
      recoveryTagMultiplier (recoveredCoherence (fun s => Complex.normSq (u s)) h J ω τ) i j := by
  let z := recoveredCoherence (fun s => Complex.normSq (u s)) h J ω τ
  have h01 (R : Matrix (Fin 2) (Fin 2) ℂ) : reflectionLogicalStep e u h J ω τ R 0 1 = R 0 1 * z := by
    simpa only [Function.iterate_one,pow_one] using reflectionLogicalStep_iterate_offdiag e u h J hh hJ ω τ R 1
  have h10 : reflectionLogicalStep e u h J ω τ ρ 1 0 = ρ 1 0 * star z := by
    have ht := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1)
      (reflectionLogicalStep_conjTranspose e u hu h J ω τ ρ)
    change star (reflectionLogicalStep e u h J ω τ ρ 1 0) = reflectionLogicalStep e u h J ω τ ρᴴ 0 1 at ht
    rw [h01,Matrix.conjTranspose_apply] at ht
    simpa only [star_mul,star_star,mul_comm (star z)] using congrArg star ht
  fin_cases i <;> fin_cases j
  · exact (reflectionLogicalStep_diag e u hu h J ω τ ρ 0).trans (by simp [recoveryTagMultiplier])
  · simpa [recoveryTagMultiplier] using h01 ρ
  · simpa [recoveryTagMultiplier] using h10
  · exact (reflectionLogicalStep_diag e u hu h J ω τ ρ 1).trans (by simp [recoveryTagMultiplier])

/-- Every physical recovery slice attenuates and rotates the selected
slot's coherence, also on off-diagonal spectator blocks. -/
theorem reflectionEntangledMemoryStep_apply
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s) (ω τ : ℝ)
    (ρ : Logical(a)) (r s : Fin a) (i j : Fin 2) :
    reflectionEntangledMemoryStep e u hu h J ω τ ρ (stinespringBlockIndex r i) (stinespringBlockIndex s j) =
      ρ (stinespringBlockIndex r i) (stinespringBlockIndex s j) *
        recoveryTagMultiplier (recoveredCoherence (fun s => Complex.normSq (u s)) h J ω τ) i j := by
  change spectatorBlock (reflectionEntangledMemoryStep e u hu h J ω τ ρ) r s i j = _
  rw [reflectionEntangledMemoryStep_block,reflectionLogicalStep_apply_multiplier e u hu h J hh hJ]
  rfl

/-- Repeating the same slot recovery multiplies all spectator blocks by
the same scalar power on that slot. -/
theorem reflectionEntangledMemoryStep_iterate_apply
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s) (ω τ : ℝ)
    (ρ : Logical(a)) (r s : Fin a) (i j : Fin 2) (n : ℕ) :
    ((reflectionEntangledMemoryStep e u hu h J ω τ)^[n] ρ)
      (stinespringBlockIndex r i) (stinespringBlockIndex s j) =
      ρ (stinespringBlockIndex r i) (stinespringBlockIndex s j) *
        recoveryTagMultiplier (recoveredCoherence (fun s => Complex.normSq (u s)) h J ω τ) i j ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',reflectionEntangledMemoryStep_apply e u hu h J hh hJ,ih,pow_succ,mul_assoc]

/-- The fixed recovery control from the retained physical register back
onto the tagged code in the same memory slot. -/
def reflectionMemoryRecovery (a : ℕ) (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) :
    QuantumChannel ((a*2)*d) ((a*2)*d) :=
  composeFixedChannel (reflectionMemoryEncoder a e u hu) (reflectionMemoryDecoder a e u hu)

/-- Every finite active-slot cycle agrees with the encoded logical
attenuation, before the last physical dephasing and readout. -/
theorem reflectionMemoryRecovery_iterate_encoded
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (ω τ : ℝ) (ρ : Logical(a)) (m : ℕ) :
    (((reflectionMemoryRecovery a e u hu).applyMat ∘ diagonalDephasingWithAncilla h J ω τ)^[m]
        ((reflectionMemoryEncoder a e u hu).applyMat ρ)) =
      (reflectionMemoryEncoder a e u hu).applyMat ((reflectionEntangledMemoryStep e u hu h J ω τ)^[m] ρ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    simp only [Function.comp_apply,reflectionMemoryRecovery,composeFixedChannel_apply,reflectionEntangledMemoryStep]

/-- A fixed CPTP control decodes the retained logical memory in the
current basis and re-encodes the next selected slot. -/
def changeReflectionMemorySlot (a : ℕ) (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (q : Fin (a*2) ≃ Fin (a*2)) : QuantumChannel ((a*2)*d) ((a*2)*d) :=
  composeFixedChannel (reflectionMemoryEncoder a e u hu)
    (composeFixedChannel (permutationFixedChannel q) (reflectionMemoryDecoder a e u hu))

/-- At a slot boundary the decoded state is permuted and re-encoded,
with no measurement of any spectator qubit. -/
theorem changeReflectionMemorySlot_apply (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (q : Fin (a*2) ≃ Fin (a*2)) (ρ : Physical(a,d)) :
    (changeReflectionMemorySlot a e u hu q).applyMat ρ =
      (reflectionMemoryEncoder a e u hu).applyMat
        (Matrix.reindex q q ((reflectionMemoryDecoder a e u hu).applyMat ρ)) := by
  simp only [changeReflectionMemorySlot,composeFixedChannel_apply,permutationFixedChannel_apply]

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
