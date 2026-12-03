import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.QuantumPurify
import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Thresholds

/-!
# Lemma 1(2) (quantum stability reduction) and the quantum threshold (eps-qmi)

* `lemma1_quantum`: from `I(A;B)_ρ ≥ 2 log₂ d - η` and `I(A;B)_σ ≤ η` on `ℂ^d ⊗ ℂ^{d_B}` to exact
  extremizers `ρ̃, σ̃` on `ℂ^d ⊗ (ℂ^{d_B} ⊗ ℂ^{d²})` with
  `T(ρ̃, σ̃) ≤ T(ρ, σ) + (2 ln 2 η)^{1/4} + √((ln 2/2) η)`; `σ̃ = σ_A ⊗ σ_B ⊗ |0⟩⟨0|`.
* The swap `A ↔ B`, which preserves `I(A;B)` and does not increase `T`.
* `qmiModulus d ε = sup {|I(A;B)_ρ - I(A;B)_σ| : min(d_A, d_B) = d, T(ρ, σ) ≤ ε}` (all finite
  dimensions), `epsStarQMI d = inf {ε ∈ [0,1] : qmiModulus d ε = 2 log₂ d}`, and
  `epsStarQMI d = √(1 - 1/d)` (Theorem 4(3), eq. (eps-qmi)).
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

section Product

variable {dA dB : ℕ}

lemma qMI_eq_of_mat (ρ : DensityMatrix (dA * dB)) {M : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ}
    (h : ρ.mat = M) :
    qMutualInfo dA dB ρ = matEntropy (partialTraceB (dA := dA) (dB := dB) M) +
      matEntropy (partialTraceA (dA := dA) (dB := dB) M) - matEntropy M := by
  unfold qMutualInfo
  rw [← matEntropy_eq_vonNeumannEntropy, h]

/-- Product states have zero mutual information. -/
lemma qMI_kron (ρ : DensityMatrix (dA * dB)) {α : Matrix (Fin dA) (Fin dA) ℂ}
    {β : Matrix (Fin dB) (Fin dB) ℂ} (hα : α.PosSemidef) (hαt : α.trace = 1) (hβ : β.PosSemidef)
    (hβt : β.trace = 1) (h : ρ.mat = kronMat α β) : qMutualInfo dA dB ρ = 0 := by
  rw [qMI_eq_of_mat ρ h, partialTraceB_kronMat, partialTraceA_kronMat, hαt, hβt, one_smul,
    one_smul, matEntropy_kronMat hα hαt hβ hβt]
  ring

end Product

section Lemma1

variable {d dB : ℕ}

/-- **Lemma 1(2) (quantum stability reduction to exact extremizers), eq. (stab-quantum).**
Let `ρ, σ` be states on `ℂ^d ⊗ ℂ^{d_B}` with `I(A;B)_ρ ≥ 2 log₂ d - η` and `I(A;B)_σ ≤ η`. On
`ℂ^d ⊗ ℂ^{d_B · d²}` (the paper's `H_B̃ = H_B ⊗ ℂ^{d²}`, index `b·d² + c`) there are states
`ρ̃, σ̃` with `I(A;B̃)_ρ̃ = 2 log₂ d`, `I(A;B̃)_σ̃ = 0` and
`T(ρ̃, σ̃) ≤ T(ρ, σ) + (2 ln 2 η)^{1/4} + √((ln 2/2) η)`. (The paper assumes `d ≥ 2`, `d ≤ d_B`
and `η ∈ (0,1)`; none of these is needed.) -/
theorem lemma1_quantum (hd : 0 < d) (ρ σ : DensityMatrix (d * dB)) {η : ℝ}
    (hρ : 2 * log2 d - η ≤ qMutualInfo d dB ρ) (hσ : qMutualInfo d dB σ ≤ η) :
    ∃ ρt σt : DensityMatrix (d * (dB * (d * d))),
      qMutualInfo d (dB * (d * d)) ρt = 2 * log2 d ∧ qMutualInfo d (dB * (d * d)) σt = 0 ∧
      traceDistance ρt σt ≤
        traceDistance ρ σ + (2 * Real.log 2 * η) ^ (1 / 4 : ℝ) + Real.sqrt (Real.log 2 / 2 * η) := by
  have he : 0 < d * d := Nat.mul_pos hd hd
  have hJ : (bigJ d dB (d * d))ᴴ * bigJ d dB (d * d) = 1 := bigJ_iso he
  obtain ⟨ρt, hρt, hT1⟩ := rho_side hd ρ hρ
  set τ := kronDensity (margA σ) (margB σ) with hτdef
  set ρe := conjState (bigJ d dB (d * d)) hJ ρ
  set σe := conjState (bigJ d dB (d * d)) hJ σ
  set σt := conjState (bigJ d dB (d * d)) hJ τ
  refine ⟨ρt, σt, hρt, ?_, ?_⟩
  · -- `σ̃ = σ_A ⊗ (σ_B ⊗ |0⟩⟨0|)` is a product state
    have hσB := (margB σ).posSemidef
    have hjβ : (embJ dB (d * d) * (margB σ).mat * (embJ dB (d * d))ᴴ).PosSemidef :=
      hσB.mul_mul_conjTranspose_same _
    have hjβt : (embJ dB (d * d) * (margB σ).mat * (embJ dB (d * d))ᴴ).trace = 1 := by
      rw [Matrix.trace_mul_cycle, embJ_iso he, Matrix.one_mul, (margB σ).trace_one]
    have hmat : σt.mat = kronMat (margA σ).mat
        (embJ dB (d * d) * (margB σ).mat * (embJ dB (d * d))ᴴ) := by
      change bigJ d dB (d * d) * kronMat (margA σ).mat (margB σ).mat * (bigJ d dB (d * d))ᴴ = _
      exact bigJ_kron _ _
    exact qMI_kron σt (margA σ).posSemidef (margA σ).trace_one hjβ hjβt hmat
  · -- triangle inequality through `ρ ⊗ |0⟩⟨0|` and `σ ⊗ |0⟩⟨0|`
    have h1 : traceDistance ρt ρe ≤ (2 * Real.log 2 * η) ^ (1 / 4 : ℝ) := by
      rw [traceDistance_symm]; exact hT1
    have h2 : traceDistance ρe σe ≤ traceDistance ρ σ := traceDistance_conjState_le _ hJ ρ σ
    have h3 : traceDistance σe σt ≤ Real.sqrt (Real.log 2 / 2 * η) := by
      refine (traceDistance_conjState_le _ hJ σ τ).trans ?_
      have hp := pinsker_qMI σ
      have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
      apply Real.le_sqrt_of_sq_le
      have := mul_le_mul_of_nonneg_left hσ hl.le
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    calc traceDistance ρt σt ≤ traceDistance ρt ρe + traceDistance ρe σt :=
          traceDistance_triangle ρt ρe σt
      _ ≤ traceDistance ρt ρe + (traceDistance ρe σe + traceDistance σe σt) :=
          add_le_add le_rfl (traceDistance_triangle ρe σe σt)
      _ ≤ (2 * Real.log 2 * η) ^ (1 / 4 : ℝ) +
            (traceDistance ρ σ + Real.sqrt (Real.log 2 / 2 * η)) :=
          add_le_add h1 (add_le_add h2 h3)
      _ = _ := by rw [add_left_comm, ← add_assoc]

end Lemma1

section Swap

variable {dA dB : ℕ}

/-- The index swap `Fin (d_B · d_A) ≃ Fin (d_A · d_B)`, `(b, a) ↦ (a, b)`. -/
def swapEquiv (dA dB : ℕ) : Fin (dB * dA) ≃ Fin (dA * dB) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

lemma swapEquiv_pair (b : Fin dB) (a : Fin dA) :
    swapEquiv dA dB (finProdFinEquiv (b, a)) = finProdFinEquiv (a, b) := by
  simp [swapEquiv]

lemma trace_submatrix_equiv' {a b : ℕ} (e : Fin a ≃ Fin b) (M : Matrix (Fin b) (Fin b) ℂ) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => M i i)

lemma matEntropy_submatrix_equiv' {a b : ℕ} (e : Fin a ≃ Fin b) (M : Matrix (Fin b) (Fin b) ℂ) :
    matEntropy (M.submatrix e e) = matEntropy M := by
  have hab : a = b := by simpa using Fintype.card_congr e
  subst hab
  exact matEntropy_submatrix_equiv e M

/-- `ρ_{AB} ↦ ρ_{BA}`. -/
def swapState (ρ : DensityMatrix (dA * dB)) : DensityMatrix (dB * dA) where
  mat := ρ.mat.submatrix (swapEquiv dA dB) (swapEquiv dA dB)
  posSemidef := ρ.posSemidef.submatrix _
  trace_one := by rw [trace_submatrix_equiv', ρ.trace_one]

lemma qMI_swap (ρ : DensityMatrix (dA * dB)) :
    qMutualInfo dB dA (swapState ρ) = qMutualInfo dA dB ρ := by
  have hB : partialTraceB (dA := dB) (dB := dA) (swapState ρ).mat =
      partialTraceA (dA := dA) (dB := dB) ρ.mat := by
    ext b b'
    rw [ptB_pair, ptA_pair]
    simp only [swapState, Matrix.submatrix_apply, swapEquiv_pair]
  have hA : partialTraceA (dA := dB) (dB := dA) (swapState ρ).mat =
      partialTraceB (dA := dA) (dB := dB) ρ.mat := by
    ext a a'
    rw [ptA_pair, ptB_pair]
    simp only [swapState, Matrix.submatrix_apply, swapEquiv_pair]
  unfold qMutualInfo
  rw [hA, hB, ← matEntropy_eq_vonNeumannEntropy, ← matEntropy_eq_vonNeumannEntropy]
  change _ + _ - matEntropy (ρ.mat.submatrix (swapEquiv dA dB) (swapEquiv dA dB)) = _
  rw [matEntropy_submatrix_equiv']
  ring

lemma traceDistance_swap_le (ρ σ : DensityMatrix (dA * dB)) :
    traceDistance (swapState ρ) (swapState σ) ≤ traceDistance ρ σ := by
  set e := swapEquiv dA dB
  refine traceDistance_le_of_pullback _ _ _ _ fun X hX hIX =>
    ⟨X.submatrix e.symm e.symm, hX.submatrix _, ?_, ?_⟩
  · have : (1 : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) - X.submatrix e.symm e.symm =
        (1 - X).submatrix e.symm e.symm := by
      ext i j; simp [Matrix.one_apply]
    rw [this]; exact hIX.submatrix _
  · congr 1
    change (X * (ρ.mat.submatrix e e - σ.mat.submatrix e e)).trace = _
    have h1 : ρ.mat.submatrix e e - σ.mat.submatrix e e = (ρ.mat - σ.mat).submatrix e e := by
      ext i j; simp
    have h2 : X = (X.submatrix e.symm e.symm).submatrix e e := by
      ext i j; simp
    rw [h1]
    conv_lhs => rw [h2]
    rw [Matrix.submatrix_mul_equiv, trace_submatrix_equiv']

end Swap

section Bounds

variable {dA dB : ℕ}

lemma dims_pos (ρ : DensityMatrix (dA * dB)) : 0 < dA ∧ 0 < dB := by
  have h : 0 < dA * dB := by
    rcases Nat.eq_zero_or_pos (dA * dB) with h | h
    · have := ρ.trace_one
      have e : ρ.mat.trace = 0 := by
        unfold Matrix.trace
        exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
      rw [e] at this; exact absurd this zero_ne_one
    · exact h
  exact ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩

/-- `I(A;B)_ρ ≤ 2 log₂ d_A` (Araki–Lieb via the Gram state). -/
lemma qMI_le_A (ρ : DensityMatrix (dA * dB)) : qMutualInfo dA dB ρ ≤ 2 * log2 dA := by
  obtain ⟨hA, -⟩ := dims_pos ρ
  obtain ⟨hG, hGB, hGA⟩ := gram_entropies ρ
  have hsub := (subadd_with_eq (gramState ρ)).1
  rw [hG, hGB, hGA] at hsub
  have hAle := matEntropy_le_log2_of_posSemidef_trace_one
    (partialTraceB_posSemidef ρ.posSemidef) (by rw [partialTraceB_trace, ρ.trace_one]) hA
  unfold qMutualInfo
  linarith

lemma qMI_le_B (ρ : DensityMatrix (dA * dB)) : qMutualInfo dA dB ρ ≤ 2 * log2 dB := by
  rw [← qMI_swap]; exact qMI_le_A _

lemma qMI_le_min (ρ : DensityMatrix (dA * dB)) :
    qMutualInfo dA dB ρ ≤ 2 * log2 (min dA dB : ℕ) := by
  rcases le_total dA dB with h | h
  · rw [min_eq_left h]; exact qMI_le_A ρ
  · rw [min_eq_right h]; exact qMI_le_B ρ

end Bounds

section QThreshold

/-- The set whose supremum is `M_d^Q(ε)`: all finite-dimensional `ℂ^{d_A} ⊗ ℂ^{d_B}` with
`min(d_A, d_B) = d`. -/
def qmiGapSet (d : ℕ) (ε : ℝ) : Set ℝ :=
  {t : ℝ | ∃ (dA dB : ℕ) (ρ σ : DensityMatrix (dA * dB)), min dA dB = d ∧
    traceDistance ρ σ ≤ ε ∧ t = |qMutualInfo dA dB ρ - qMutualInfo dA dB σ|}

/-- `M_d^Q(ε)`, the uniform continuity modulus of quantum mutual information. -/
noncomputable def qmiModulus (d : ℕ) (ε : ℝ) : ℝ := sSup (qmiGapSet d ε)

/-- `ε*_QMI(d) = inf { ε ∈ [0,1] : M_d^Q(ε) = 2 log₂ d }`. -/
noncomputable def epsStarQMI (d : ℕ) : ℝ :=
  sInf {ε : ℝ | ε ∈ Set.Icc (0 : ℝ) 1 ∧ qmiModulus d ε = 2 * log2 d}

variable {d : ℕ}

lemma qmiGapSet_le {ε : ℝ} : ∀ t ∈ qmiGapSet d ε, t ≤ 2 * log2 d := by
  rintro t ⟨dA, dB, ρ, σ, hmin, _, rfl⟩
  have h1 := qMI_le_min ρ
  have h2 := qMI_le_min σ
  have h3 := qMI_nonneg ρ
  have h4 := qMI_nonneg σ
  rw [hmin] at h1 h2
  rw [abs_le]; constructor <;> linarith

lemma qmiGapSet_nonempty (hd : 2 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) : (qmiGapSet d ε).Nonempty :=
  ⟨_, d, d, pureState (e00 d) (e00_norm (by omega)), pureState (e00 d) (e00_norm (by omega)),
    min_self d, by rw [traceDistance_self]; exact hε, rfl⟩

lemma qmiModulus_le (hd : 2 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) : qmiModulus d ε ≤ 2 * log2 d :=
  csSup_le (qmiGapSet_nonempty hd hε) qmiGapSet_le

lemma le_qmiModulus {ε t : ℝ} (ht : t ∈ qmiGapSet d ε) : t ≤ qmiModulus d ε :=
  le_csSup ⟨_, qmiGapSet_le⟩ ht

lemma epsQMI_mem (hd : 2 ≤ d) : 0 ≤ Real.sqrt (1 - 1 / d) ∧ Real.sqrt (1 - 1 / d) ≤ 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [Real.sqrt_le_one]
  have : (0 : ℝ) ≤ 1 / d := by positivity
  linarith

/-- At and above `√(1 - 1/d)` the quantum modulus saturates (pair `(Φ_d, |00⟩)`). -/
lemma qmiModulus_eq_of_ge (hd : 2 ≤ d) {ε : ℝ} (hε : Real.sqrt (1 - 1 / d) ≤ ε) :
    qmiModulus d ε = 2 * log2 d := by
  have h0 := (epsQMI_mem hd).1
  refine le_antisymm (qmiModulus_le hd (h0.trans hε)) (le_qmiModulus ?_)
  refine ⟨d, d, pureState (phiVec d) (phiVec_norm (by omega)),
    pureState (e00 d) (e00_norm (by omega)), min_self d, (traceDistance_phi_e00 hd).symm ▸ hε, ?_⟩
  rw [qMI_phi (by omega), qMI_e00 (by omega), sub_zero, abs_of_nonneg]
  unfold log2
  have : 0 ≤ Real.log d / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega)))
      (Real.log_nonneg (by norm_num))
  linarith

/-- A small `η > 0` with `(2 ln 2 η)^{1/4} + √((ln 2/2) η) < δ`. -/
lemma exists_eta_q {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      (2 * Real.log 2 * η) ^ (1 / 4 : ℝ) + Real.sqrt (Real.log 2 / 2 * η) < δ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set x := min ((δ / 2) ^ 4) (δ ^ 2) / 2 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < (δ / 2) ^ 4 := by
    have := min_le_left ((δ / 2) ^ 4) (δ ^ 2); have : 0 < (δ / 2) ^ 4 := by positivity
    rw [hx]; linarith
  have hx2 : x < δ ^ 2 := by
    have := min_le_right ((δ / 2) ^ 4) (δ ^ 2); have : 0 < δ ^ 2 := by positivity
    rw [hx]; linarith
  refine ⟨x / (2 * Real.log 2), by positivity, ?_⟩
  have e1 : 2 * Real.log 2 * (x / (2 * Real.log 2)) = x := by field_simp
  have e2 : Real.log 2 / 2 * (x / (2 * Real.log 2)) = x / 4 := by field_simp; ring
  rw [e1, e2]
  have h1 : x ^ (1 / 4 : ℝ) < δ / 2 := by
    have := Real.rpow_lt_rpow hx0.le hx1 (by norm_num : (0 : ℝ) < 1 / 4)
    have e4 : ((δ / 2) ^ 4) ^ (1 / 4 : ℝ) = δ / 2 := by
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
    rwa [e4] at this
  have h2 : Real.sqrt (x / 4) < δ / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  linarith

/-- Near-extremizers with `d_A = d` are at trace distance `≥ √(1 - 1/d) - f(η)`. -/
lemma qmi_near {dB : ℕ} (hd : 2 ≤ d) {η : ℝ} (ρ σ : DensityMatrix (d * dB))
    (hρ : 2 * log2 d - η ≤ qMutualInfo d dB ρ) (hσ : qMutualInfo d dB σ ≤ η) :
    Real.sqrt (1 - 1 / d) ≤
      traceDistance ρ σ + (2 * Real.log 2 * η) ^ (1 / 4 : ℝ) + Real.sqrt (Real.log 2 / 2 * η) := by
  obtain ⟨ρt, σt, h1, h2, h3⟩ := lemma1_quantum (by omega) ρ σ hρ hσ
  exact (extremizer_lower hd ρt σt h1 h2).trans h3

/-- Below `√(1 - 1/d)` the quantum modulus stays strictly below `2 log₂ d`. -/
lemma qmiModulus_lt (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < Real.sqrt (1 - 1 / d)) :
    qmiModulus d ε < 2 * log2 d := by
  refine lt_of_le_of_ne (qmiModulus_le hd hε0) fun heq => ?_
  obtain ⟨η, hη0, hηδ⟩ := exists_eta_q (sub_pos.mpr hε)
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup (qmiGapSet_nonempty hd hε0)
    (show 2 * log2 d - η < qmiModulus d ε by rw [heq]; linarith)
  obtain ⟨dA, dB, ρ, σ, hmin, htv, rfl⟩ := ht
  have hb : ∀ R : DensityMatrix (dA * dB),
      0 ≤ qMutualInfo dA dB R ∧ qMutualInfo dA dB R ≤ 2 * log2 d := fun R =>
    ⟨qMI_nonneg R, by have := qMI_le_min R; rwa [hmin] at this⟩
  have key : ∀ (P Q : DensityMatrix (dA * dB)), 2 * log2 (d : ℝ) - η ≤ qMutualInfo dA dB P →
      qMutualInfo dA dB Q ≤ η → traceDistance P Q ≤ ε → False := by
    intro P Q hP hQ htv
    rcases le_total dA dB with hab | hab
    · have hα : dA = d := by rw [← hmin, min_eq_left hab]
      subst hα
      have := qmi_near hd P Q hP hQ
      linarith
    · have hβ : dB = d := by rw [← hmin, min_eq_right hab]
      subst hβ
      have := qmi_near hd (swapState P) (swapState Q) (by rw [qMI_swap]; exact hP)
        (by rw [qMI_swap]; exact hQ)
      linarith [traceDistance_swap_le P Q]
  rcases near_split (hb ρ) (hb σ) hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key ρ σ h1 h2 htv
  · exact key σ ρ h1 h2 (by rw [traceDistance_symm]; exact htv)

lemma threshold_set_eq_L {M : ℝ → ℝ} {e L : ℝ} (he : 0 ≤ e ∧ e ≤ 1)
    (hge : ∀ ε, e ≤ ε → M ε = L) (hlt : ∀ ε, 0 ≤ ε → ε < e → M ε < L) :
    {ε : ℝ | ε ∈ Set.Icc (0 : ℝ) 1 ∧ M ε = L} = Set.Icc e 1 := by
  ext ε
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h0, h1⟩, hM⟩
    refine ⟨?_, h1⟩
    by_contra hcon
    push Not at hcon
    exact (hlt ε h0 hcon).ne hM
  · rintro ⟨h0, h1⟩
    exact ⟨⟨he.1.trans h0, h1⟩, hge ε h0⟩

/-- **Theorem 4, Part 3, eq. (eps-qmi)**: `ε*_QMI(d) = √(1 - 1/d)`. -/
theorem epsStarQMI_eq (hd : 2 ≤ d) : epsStarQMI d = Real.sqrt (1 - 1 / d) := by
  unfold epsStarQMI
  rw [threshold_set_eq_L (epsQMI_mem hd) (fun ε h => qmiModulus_eq_of_ge hd h)
    (fun ε h0 h => qmiModulus_lt hd h0 h)]
  exact csInf_Icc (epsQMI_mem hd).2

end QThreshold

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
