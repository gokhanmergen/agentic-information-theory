import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Coupling
import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.AlhejjiSmith

/-!
# Theorem 1 (equal one marginal) and the combined bound of Theorem 2(1)
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

section CMI

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- `I(X;Y|Z) = H(X|Z) - H(X|Y,Z)`. -/
lemma cmi_eq_condEntropy_sub (P : ProbDist (α × β × γ)) :
    condMutualInfo P = condEntropy (P.map (fun t => (t.1, t.2.2))) - condEntropy P := by
  unfold condMutualInfo condEntropy
  rw [snd_eq_map_snd, snd_eq_map_snd, map_comp_eq]
  dsimp only
  have e1 : shannonEntropy (P.map (Prod.snd ∘ fun t : α × β × γ => (t.1, t.2.2))) =
      shannonEntropy (P.map (fun t : α × β × γ => t.2.2)) := rfl
  have e2 : shannonEntropy (P.map (Prod.snd : α × β × γ → β × γ)) =
      shannonEntropy (P.map (fun t : α × β × γ => (t.2.1, t.2.2))) := rfl
  rw [e1, e2]
  ring

/-- Case 1 (`P_{XZ} = Q_{XZ}`): reduction to Alhejji–Smith for `H(X | Y, Z)`. -/
lemma cmi_equal_XZ (hα : 2 ≤ Fintype.card α) (P Q : ProbDist (α × β × γ))
    (hXZ : P.map (fun t => (t.1, t.2.2)) = Q.map (fun t => (t.1, t.2.2))) :
    |condMutualInfo P - condMutualInfo Q| ≤ phi (Fintype.card α) (tvDistance P Q) := by
  rw [cmi_eq_condEntropy_sub, cmi_eq_condEntropy_sub, hXZ]
  have h := condEntropy_abs_sub_le_phi hα P Q
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

lemma tvDistance_le_one' (P Q : ProbDist (α × β × γ)) : tvDistance P Q ≤ 1 := tvDistance_le_one P Q

/-- Theorem 1 with `d = |X|` (no assumption on `|Y|`). -/
lemma cmi_equal_marginal_fst (hα : 2 ≤ Fintype.card α) (P Q : ProbDist (α × β × γ)) {ε : ℝ}
    (hε : tvDistance P Q ≤ ε)
    (hmarg : P.map (fun t => (t.1, t.2.2)) = Q.map (fun t => (t.1, t.2.2)) ∨
      P.map (fun t => (t.2.1, t.2.2)) = Q.map (fun t => (t.2.1, t.2.2))) :
    |condMutualInfo P - condMutualInfo Q| ≤ phi (Fintype.card α) ε := by
  have hδ := tvDistance_nonneg P Q
  have hmono := phi_mono hα hδ hε
  rcases hmarg with h | h
  · exact (cmi_equal_XZ hα P Q h).trans hmono
  · have h1 := cmi_equal_YZ_exact P Q hα h
    have h2 := fanoFn_le_phi hα hδ (tvDistance_le_one P Q)
    unfold fanoFn at h2
    linarith

/-- Swapping `X` and `Y`. -/
noncomputable def swapXY (P : ProbDist (α × β × γ)) : ProbDist (β × α × γ) :=
  P.map (fun t => (t.2.1, t.1, t.2.2))

lemma swapXY_XZ (P : ProbDist (α × β × γ)) :
    (swapXY P).map (fun t => (t.1, t.2.2)) = P.map (fun t => (t.2.1, t.2.2)) := by
  unfold swapXY; rw [map_comp_eq]; rfl

lemma swapXY_YZ (P : ProbDist (α × β × γ)) :
    (swapXY P).map (fun t => (t.2.1, t.2.2)) = P.map (fun t => (t.1, t.2.2)) := by
  unfold swapXY; rw [map_comp_eq]; rfl

lemma swapXY_tv (P Q : ProbDist (α × β × γ)) :
    tvDistance (swapXY P) (swapXY Q) ≤ tvDistance P Q := tvDistance_map_le _ P Q

lemma swapXY_cmi (P : ProbDist (α × β × γ)) : condMutualInfo (swapXY P) = condMutualInfo P :=
  condMutualInfo_swapXY P

/-- **Theorem 1, eq. (equal-marginal)**: with `d = min(|X|, |Y|) ≥ 2`, `TV(P, Q) ≤ ε`, and either
`P_{XZ} = Q_{XZ}` or `P_{YZ} = Q_{YZ}`, `|I(X;Y|Z)_P - I(X;Y|Z)_Q| ≤ φ_d(ε)`. -/
theorem cmi_equal_marginal (P Q : ProbDist (α × β × γ))
    (hd : 2 ≤ min (Fintype.card α) (Fintype.card β)) {ε : ℝ} (hε : tvDistance P Q ≤ ε)
    (hmarg : P.map (fun t => (t.1, t.2.2)) = Q.map (fun t => (t.1, t.2.2)) ∨
      P.map (fun t => (t.2.1, t.2.2)) = Q.map (fun t => (t.2.1, t.2.2))) :
    |condMutualInfo P - condMutualInfo Q| ≤ phi (min (Fintype.card α) (Fintype.card β)) ε := by
  rcases le_total (Fintype.card α) (Fintype.card β) with h | h
  · rw [min_eq_left h] at hd ⊢
    exact cmi_equal_marginal_fst hd P Q hε hmarg
  · rw [min_eq_right h] at hd ⊢
    have := cmi_equal_marginal_fst hd (swapXY P) (swapXY Q) ((swapXY_tv P Q).trans hε)
      (by
        rcases hmarg with h' | h'
        · right; rw [swapXY_YZ, swapXY_YZ, h']
        · left; rw [swapXY_XZ, swapXY_XZ, h'])
    rwa [swapXY_cmi, swapXY_cmi] at this

/-- Triangle bound `2 φ_{|X|}(ε)` from Alhejji–Smith applied to `H(X|Z)` and `H(X|Y,Z)`. -/
lemma cmi_two_phi_fst (hα : 2 ≤ Fintype.card α) (P Q : ProbDist (α × β × γ)) {ε : ℝ}
    (hε : tvDistance P Q ≤ ε) :
    |condMutualInfo P - condMutualInfo Q| ≤ 2 * phi (Fintype.card α) ε := by
  have hδ := tvDistance_nonneg P Q
  rw [cmi_eq_condEntropy_sub, cmi_eq_condEntropy_sub]
  have h1 := condEntropy_abs_sub_le_phi hα (P.map (fun t => (t.1, t.2.2)))
    (Q.map (fun t => (t.1, t.2.2)))
  have h1' := phi_mono hα (tvDistance_nonneg _ _)
    ((tvDistance_map_le (fun t : α × β × γ => (t.1, t.2.2)) P Q).trans hε)
  have h2 := condEntropy_abs_sub_le_phi hα P Q
  have h2' := phi_mono hα hδ hε
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Theorem 2(1), eq. (general-upper-combined)**:
`|ΔI| ≤ min(log₂ d, 2 φ_d(ε), 2 h(ε) + ε log₂ d)` for `TV(P, Q) ≤ ε ≤ 1`, `d = min(|X|,|Y|) ≥ 2`. -/
theorem cmi_general_combined (P Q : ProbDist (α × β × γ))
    (hd : 2 ≤ min (Fintype.card α) (Fintype.card β)) {ε : ℝ} (hε : tvDistance P Q ≤ ε)
    (hε1 : ε ≤ 1) :
    |condMutualInfo P - condMutualInfo Q| ≤
      min (log2 (min (Fintype.card α) (Fintype.card β) : ℕ))
        (min (2 * phi (min (Fintype.card α) (Fintype.card β)) ε)
          (2 * binaryEntropy ε + ε * log2 (min (Fintype.card α) (Fintype.card β) : ℕ))) := by
  have hα : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hβ : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  have hg := cmi_general P Q hε hε1
  have htri : |condMutualInfo P - condMutualInfo Q| ≤
      2 * phi (min (Fintype.card α) (Fintype.card β)) ε := by
    rcases le_total (Fintype.card α) (Fintype.card β) with h | h
    · rw [min_eq_left h] at hd ⊢
      exact cmi_two_phi_fst hd P Q hε
    · rw [min_eq_right h] at hd ⊢
      have := cmi_two_phi_fst hd (swapXY P) (swapXY Q) ((swapXY_tv P Q).trans hε)
      rwa [swapXY_cmi, swapXY_cmi] at this
  exact le_min (hg.trans (min_le_left _ _)) (le_min htri (hg.trans (min_le_right _ _)))

/-- The closed form of the combined bound on `[0, 1 - 1/d]` stated after
eq. (general-upper-combined). -/
lemma combined_closed_form {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 - 1 / (d : ℝ)) :
    min (log2 (d : ℝ)) (min (2 * phi d ε) (2 * binaryEntropy ε + ε * log2 (d : ℝ))) =
      min (log2 (d : ℝ))
        (2 * binaryEntropy ε + ε * min (log2 (d : ℝ)) (2 * log2 ((d : ℝ) - 1))) := by
  congr 1
  unfold phi fanoFn
  rw [if_pos hε, mul_min_of_nonneg _ _ hε0, ← min_add_add_left, min_comm]
  congr 1 <;> ring

end CMI

/-! ### Mutual information versions (trivial `Z`) -/

section MI

variable {α β : Type*} [Fintype α] [Fintype β]

lemma withUnit_XZ (P : ProbDist (α × β)) :
    (withUnit P).map (fun t => (t.1, t.2.2)) = P.fst.map (fun a => (a, ())) := by
  unfold withUnit; rw [fst_eq_map_fst, map_comp_eq, map_comp_eq]; rfl

lemma withUnit_YZ (P : ProbDist (α × β)) :
    (withUnit P).map (fun t => (t.2.1, t.2.2)) = P.snd.map (fun b => (b, ())) := by
  unfold withUnit; rw [snd_eq_map_snd, map_comp_eq, map_comp_eq]; rfl

/-- **Theorem 1 for mutual information**: if `P_X = Q_X` or `P_Y = Q_Y`, then
`|I(X;Y)_P - I(X;Y)_Q| ≤ φ_d(ε)`. -/
theorem mi_equal_marginal (P Q : ProbDist (α × β))
    (hd : 2 ≤ min (Fintype.card α) (Fintype.card β)) {ε : ℝ} (hε : tvDistance P Q ≤ ε)
    (hmarg : P.fst = Q.fst ∨ P.snd = Q.snd) :
    |mutualInfo P - mutualInfo Q| ≤ phi (min (Fintype.card α) (Fintype.card β)) ε := by
  rw [mutualInfo_eq_withUnit, mutualInfo_eq_withUnit]
  refine cmi_equal_marginal _ _ hd ((tvDistance_withUnit_le P Q).trans hε) ?_
  rcases hmarg with h | h
  · left; rw [withUnit_XZ, withUnit_XZ, h]
  · right; rw [withUnit_YZ, withUnit_YZ, h]

/-- **Theorem 2(1) combined bound for mutual information.** -/
theorem mi_general_combined (P Q : ProbDist (α × β))
    (hd : 2 ≤ min (Fintype.card α) (Fintype.card β)) {ε : ℝ} (hε : tvDistance P Q ≤ ε)
    (hε1 : ε ≤ 1) :
    |mutualInfo P - mutualInfo Q| ≤
      min (log2 (min (Fintype.card α) (Fintype.card β) : ℕ))
        (min (2 * phi (min (Fintype.card α) (Fintype.card β)) ε)
          (2 * binaryEntropy ε + ε * log2 (min (Fintype.card α) (Fintype.card β) : ℕ))) := by
  rw [mutualInfo_eq_withUnit, mutualInfo_eq_withUnit]
  exact cmi_general_combined _ _ hd ((tvDistance_withUnit_le P Q).trans hε) hε1

end MI

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
