import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryKraus

/-! The logical tag readout, as a finite CPTP channel rather than a
formal trace of selected matrix entries. -/

open InfoTheory
open scoped BigOperators InnerProductSpace InnerProduct Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {d : ℕ}

local notation "Probe" => EuclideanSpace ℂ (Fin d)
local notation "Tagged" => Matrix (Fin (2*d)) (Fin (2*d)) ℂ

private def decoderKraus (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (k : Fin d) :
    Matrix (Fin 2) (Fin (2*d)) ℂ :=
  Matrix.of fun i x =>
    let p := (finProdFinEquiv (m := 2) (n := d)).symm x
    if i = p.1 then D i k p.2 else 0

@[simp] private theorem decoderKraus_apply (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ)
    (k : Fin d) (i j : Fin 2) (s : Fin d) :
    decoderKraus D k i (stinespringBlockIndex j s) = if i = j then D i k s else 0 := by
  simp only [decoderKraus, Matrix.of_apply, stinespringBlockIndex, Equiv.symm_apply_apply]

/-- Finite CPTP decoding, with one discarded probe index per Kraus matrix. -/
def taggedDecoderChannel (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (hD : ∀ i, (D i)ᴴ * D i = 1) :
    QuantumChannel (2*d) 2 where
  numKraus := d
  kraus := decoderKraus D
  tracePreserving := by
    classical
    let e : Fin 2 × Fin d ≃ Fin (2*d) := finProdFinEquiv
    ext x y
    obtain ⟨⟨i,s⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨j,t⟩,rfl⟩ := e.surjective y
    change (∑ k, (decoderKraus D k)ᴴ * decoderKraus D k)
        (stinespringBlockIndex i s) (stinespringBlockIndex j t) =
      (1 : Tagged) (stinespringBlockIndex i s) (stinespringBlockIndex j t)
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, decoderKraus_apply]
    by_cases hij : i = j
    · subst j
      have hk (k : Fin d) : (∑ a : Fin 2,
          star (if a = i then D a k s else 0) * (if a = i then D a k t else 0)) =
          star (D i k s) * D i k t := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
      simp only [hk]
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M s t) (hD i)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
      rw [h]
      simp [Matrix.one_apply, stinespringBlockIndex]
    · have hk (k : Fin d) : (∑ a : Fin 2,
          star (if a = i then D a k s else 0) * (if a = j then D a k t else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        by_cases hi : a = i
        · subst a
          simp [hij]
        · simp [hi]
      simp only [hk, Finset.sum_const_zero]
      simp [Matrix.one_apply, stinespringBlockIndex, hij]

/-- The physical decoder realizes the partial trace in the logical formula. -/
theorem taggedDecoderChannel_apply (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ)
    (hD : ∀ i, (D i)ᴴ * D i = 1) (P : Tagged) :
    (taggedDecoderChannel D hD).applyMat P = decodedTagMatrix D P := by
  classical
  let e : Fin 2 × Fin d ≃ Fin (2*d) := finProdFinEquiv
  ext i j
  simp only [QuantumChannel.applyMat, taggedDecoderChannel, Matrix.sum_apply, decodedTagMatrix, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type]
  have h (a : Fin 2) (s : Fin d) :
      ((decoderKraus D k)ᴴ) (e (a,s)) j = star (if j = a then D j k s else 0) := by
    rw [Matrix.conjTranspose_apply]
    exact congrArg star (decoderKraus_apply D k j a s)
  simp_rw [h]
  rw [Finset.sum_eq_single j]
  · simp only [if_pos]
    apply Finset.sum_congr rfl
    intro b _
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type]
    have hu (a : Fin 2) (s : Fin d) :
        decoderKraus D k i (e (a,s)) = if i = a then D i k s else 0 :=
      decoderKraus_apply D k i a s
    simp_rw [hu]
    rw [Finset.sum_eq_single i]
    · simp only [if_pos, Finset.sum_mul]
      rfl
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

/-- The isometry with one code vector in each orthogonal tag. -/
def taggedEncoderMatrix (u : Fin 2 → Probe) : Matrix (Fin (2*d)) (Fin 2) ℂ :=
  Matrix.of fun x j =>
    let p := (finProdFinEquiv (m := 2) (n := d)).symm x
    if p.1 = j then u p.1 p.2 else 0

@[simp] private theorem taggedEncoderMatrix_apply (u : Fin 2 → Probe)
    (i j : Fin 2) (s : Fin d) :
    taggedEncoderMatrix u (stinespringBlockIndex i s) j = if i = j then u i s else 0 := by
  simp only [taggedEncoderMatrix, Matrix.of_apply, stinespringBlockIndex, Equiv.symm_apply_apply]

private theorem taggedEncoderMatrix_isometry (u : Fin 2 → Probe) (hu : ∀ i, ‖u i‖ = 1) :
    (taggedEncoderMatrix u)ᴴ * taggedEncoderMatrix u = 1 := by
  classical
  let e : Fin 2 × Fin d ≃ Fin (2*d) := finProdFinEquiv
  ext i j
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type]
  have h (k l : Fin 2) (s : Fin d) :
      taggedEncoderMatrix u (e (k,s)) l = if k = l then u k s else 0 :=
    taggedEncoderMatrix_apply u k l s
  simp only [Matrix.conjTranspose_apply, h]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst j
      simpa only [Matrix.one_apply, if_pos] using codeVector_trace (u i) (hu i)
    · simp [Matrix.one_apply, hij]
  · intro k _ hk
    simp [hk]
  · simp

/-- Physical encoding as a one-isometry CPTP map. -/
def taggedEncoderChannel (u : Fin 2 → Probe) (hu : ∀ i, ‖u i‖ = 1) : QuantumChannel 2 (2*d) where
  numKraus := 1
  kraus := fun _ => taggedEncoderMatrix u
  tracePreserving := by
    change (∑ _ : Fin 1, (taggedEncoderMatrix u)ᴴ * taggedEncoderMatrix u) = 1
    rw [Fin.sum_univ_one, taggedEncoderMatrix_isometry u hu]

theorem taggedEncoderChannel_apply (u : Fin 2 → Probe) (hu : ∀ i, ‖u i‖ = 1)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (taggedEncoderChannel u hu).applyMat ρ = encodedTagMatrix u ρ := by
  classical
  let e : Fin 2 × Fin d ≃ Fin (2*d) := finProdFinEquiv
  unfold QuantumChannel.applyMat taggedEncoderChannel
  rw [Fin.sum_univ_one]
  ext x y
  obtain ⟨⟨i,s⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨j,t⟩,rfl⟩ := e.surjective y
  change (taggedEncoderMatrix u * ρ * (taggedEncoderMatrix u)ᴴ)
      (stinespringBlockIndex i s) (stinespringBlockIndex j t) =
    encodedTagMatrix u ρ (stinespringBlockIndex i s) (stinespringBlockIndex j t)
  rw [Matrix.mul_apply, encodedTagMatrix_apply]
  simp only [Matrix.conjTranspose_apply, taggedEncoderMatrix_apply]
  rw [Finset.sum_eq_single j]
  · simp only [if_pos]
    congr 1
    rw [Matrix.mul_apply]
    simp only [taggedEncoderMatrix_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- The decoded logical matrix of an encoded state contracts only its
decoded code vectors. -/
theorem decodedTagMatrix_encoded (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ)
    (u : Fin 2 → Probe) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    decodedTagMatrix D (encodedTagMatrix u ρ) i j =
      (∑ k, (D i).mulVec (u i).ofLp k * star ((D j).mulVec (u j).ofLp k)) * ρ i j := by
  simp only [decodedTagMatrix, Matrix.of_apply, encodedTagMatrix_apply, Matrix.mulVec, dotProduct,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Common decoded code vectors make the decoder a left inverse of the
encoder on all logical matrices. -/
theorem taggedDecoderChannel_apply_encoded
    (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (hD : ∀ i, (D i)ᴴ * D i = 1)
    (u : Fin 2 → Probe) (v : Probe) (hv : ‖v‖ = 1) (he : ∀ i, (D i).mulVec (u i).ofLp = v.ofLp)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (taggedDecoderChannel D hD).applyMat (encodedTagMatrix u ρ) = ρ := by
  ext i j
  rw [taggedDecoderChannel_apply, decodedTagMatrix_encoded]
  simp only [he, mul_comm _ (star _), codeVector_trace v hv, one_mul]

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
