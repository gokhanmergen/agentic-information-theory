import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Mixture

/-!
# General classical MI / CMI continuity (paper, Theorem 2(1), first bound)

`|I(X;Y|Z)_P - I(X;Y|Z)_Q| ≤ min(log₂ d, 2 h(ε) + ε log₂ d)` for `TV(P, Q) ≤ ε ≤ 1`,
`d = min(|X|, |Y|)`, and the same for `I(X;Y)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

/-! ### Concavity of the binary entropy -/

lemma binaryEntropy_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hinv : (0 : ℝ) ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hlog2.le
  have h : ConcaveOn ℝ (Set.Icc 0 1) (fun x => (Real.log 2)⁻¹ * Real.binEntropy x) :=
    Real.strictConcave_binEntropy.concaveOn.smul hinv
  refine h.congr fun x hx => ?_
  rw [Known.binaryEntropy_eq_binEntropy hx.1 hx.2]
  ring

lemma binaryEntropy_one' : binaryEntropy 1 = 0 := by
  simp [binaryEntropy, negPLogP, log2]

lemma binaryEntropy_zero'' : binaryEntropy 0 = 0 := by
  simp [binaryEntropy, negPLogP, log2]

lemma binaryEntropy_nonneg' {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ binaryEntropy p :=
  add_nonneg (negPLogP_nonneg h1) (negPLogP_nonneg (by linarith))

/-- `F(ε) = 2 h(ε) + ε L` is concave on `[0, 1]` for `L ≥ 0`. -/
lemma twoH_concaveOn (L : ℝ) : ConcaveOn ℝ (Set.Icc 0 1) (fun x => 2 * binaryEntropy x + x * L) := by
  have h1 : ConcaveOn ℝ (Set.Icc 0 1) (fun x => (2 : ℝ) • binaryEntropy x) :=
    binaryEntropy_concaveOn.smul (by norm_num)
  have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => x * L) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ _ => ?_⟩
    simp only [smul_eq_mul]; ring_nf; exact le_refl _
  exact (h1.add h2).congr fun x _ => by simp [smul_eq_mul]

/-- Monotonicity of `min(L, 2h(ε) + εL)` on `[0, 1]`. -/
lemma min_twoH_mono {L δ ε : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ 1) :
    min L (2 * binaryEntropy δ + δ * L) ≤ min L (2 * binaryEntropy ε + ε * L) := by
  have hc := (twoH_concaveOn L).min_le_of_mem_Icc (x := δ) (y := 1) (z := ε)
    ⟨hδ, hδε.trans hε⟩ ⟨by norm_num, le_refl _⟩ ⟨hδε, hε⟩
  simp only [binaryEntropy_one', mul_zero, one_mul, zero_add] at hc
  refine le_min (min_le_left _ _) ?_
  calc min L (2 * binaryEntropy δ + δ * L) = min (2 * binaryEntropy δ + δ * L) L := min_comm _ _
    _ ≤ _ := hc

/-! ### The upper bound -/

section Upper

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma tv_split (P Q : ProbDist (α × β × γ)) :
    (∀ a, P.pmf a = min (P.pmf a) (Q.pmf a) + max (P.pmf a - Q.pmf a) 0) ∧
    (∀ a, Q.pmf a = min (P.pmf a) (Q.pmf a) + max (Q.pmf a - P.pmf a) 0) := by
  constructor <;> intro a <;>
  · rcases le_total (P.pmf a) (Q.pmf a) with h | h
    · rw [min_eq_left h]
      first
        | rw [max_eq_right (by linarith)]; ring
        | rw [max_eq_left (by linarith)]; ring
    · rw [min_eq_right h]
      first
        | rw [max_eq_left (by linarith)]; ring
        | rw [max_eq_right (by linarith)]; ring

/-- One-sided coupling bound with an explicit dimension factor `L` (either `log₂|α|` or
`log₂|β|`). -/
lemma cmi_sub_le_aux (P Q : ProbDist (α × β × γ)) {L : ℝ}
    (hL : ∀ w : α × β × γ → ℝ, (∀ a, 0 ≤ w a) → Jcmi w ≤ (∑ a, w a) * L) :
    condMutualInfo P - condMutualInfo Q ≤
      2 * binaryEntropy (tvDistance P Q) + tvDistance P Q * L := by
  set M : α × β × γ → ℝ := fun a => min (P.pmf a) (Q.pmf a)
  set A : α × β × γ → ℝ := fun a => max (P.pmf a - Q.pmf a) 0
  set B : α × β × γ → ℝ := fun a => max (Q.pmf a - P.pmf a) 0
  have hM : ∀ a, 0 ≤ M a := fun a => le_min (P.nonneg a) (Q.nonneg a)
  have hA : ∀ a, 0 ≤ A a := fun a => le_max_right _ _
  have hB : ∀ a, 0 ≤ B a := fun a => le_max_right _ _
  have gP := cmi_split_gap P hM hA (tv_split P Q).1
  have gQ := cmi_split_gap Q hM hB (tv_split P Q).2
  have sA : ∑ a, A a = tvDistance P Q := (tvDistance_eq_sum_pos P Q).symm
  have sB : ∑ a, B a = tvDistance P Q := (tvDistance_eq_sum_neg P Q).symm
  rw [sA] at gP
  rw [sB] at gQ
  have jA := hL A hA
  rw [sA] at jA
  have jB := (Jcmi_bounds hB).1
  rw [abs_le] at gP gQ
  linarith [gP.1, gP.2, gQ.1, gQ.2]

/-- Two-sided version with `L = log₂ d`, `d = min(|α|, |β|)`. -/
lemma cmi_abs_sub_le_twoH [Nonempty α] [Nonempty β] (P Q : ProbDist (α × β × γ)) :
    |condMutualInfo P - condMutualInfo Q| ≤
      2 * binaryEntropy (tvDistance P Q) +
        tvDistance P Q * log2 (min (Fintype.card α) (Fintype.card β) : ℕ) := by
  have hL : ∀ w : α × β × γ → ℝ, (∀ a, 0 ≤ w a) →
      Jcmi w ≤ (∑ a, w a) * log2 (min (Fintype.card α) (Fintype.card β) : ℕ) := by
    intro w hw
    rcases le_total (Fintype.card α) (Fintype.card β) with h | h
    · rw [min_eq_left h]; exact (Jcmi_bounds hw).2.1 inferInstance
    · rw [min_eq_right h]; exact (Jcmi_bounds hw).2.2 inferInstance
  rw [abs_le]
  constructor
  · have := cmi_sub_le_aux Q P hL
    rw [tvDistance_comm Q P] at this
    linarith
  · exact cmi_sub_le_aux P Q hL

lemma cmi_nonneg_le [Nonempty α] [Nonempty β] (P : ProbDist (α × β × γ)) :
    0 ≤ condMutualInfo P ∧
      condMutualInfo P ≤ log2 (min (Fintype.card α) (Fintype.card β) : ℕ) := by
  refine ⟨condMutualInfo_nonneg P, ?_⟩
  rcases le_total (Fintype.card α) (Fintype.card β) with h | h
  · rw [min_eq_left h]; exact condMutualInfo_le_log2_card_fst P
  · rw [min_eq_right h]; exact condMutualInfo_le_log2_card_snd P

lemma cmi_abs_sub_le_log [Nonempty α] [Nonempty β] (P Q : ProbDist (α × β × γ)) :
    |condMutualInfo P - condMutualInfo Q| ≤ log2 (min (Fintype.card α) (Fintype.card β) : ℕ) := by
  have hP := cmi_nonneg_le P
  have hQ := cmi_nonneg_le Q
  rw [abs_le]; constructor <;> linarith [hP.1, hP.2, hQ.1, hQ.2]

/-- **Theorem 2(1), first bound, exact distance.** -/
theorem cmi_general_exact [Nonempty α] [Nonempty β] (P Q : ProbDist (α × β × γ)) :
    |condMutualInfo P - condMutualInfo Q| ≤
      min (log2 (min (Fintype.card α) (Fintype.card β) : ℕ))
        (2 * binaryEntropy (tvDistance P Q) +
          tvDistance P Q * log2 (min (Fintype.card α) (Fintype.card β) : ℕ)) :=
  le_min (cmi_abs_sub_le_log P Q) (cmi_abs_sub_le_twoH P Q)

/-- **Theorem 2(1), eq. (general-upper)**: for `TV(P, Q) ≤ ε ≤ 1`,
`|I(X;Y|Z)_P - I(X;Y|Z)_Q| ≤ min(log₂ d, 2 h(ε) + ε log₂ d)`. -/
theorem cmi_general [Nonempty α] [Nonempty β] (P Q : ProbDist (α × β × γ)) {ε : ℝ}
    (hε : tvDistance P Q ≤ ε) (hε1 : ε ≤ 1) :
    |condMutualInfo P - condMutualInfo Q| ≤
      min (log2 (min (Fintype.card α) (Fintype.card β) : ℕ))
        (2 * binaryEntropy ε + ε * log2 (min (Fintype.card α) (Fintype.card β) : ℕ)) :=
  (cmi_general_exact P Q).trans (min_twoH_mono (tvDistance_nonneg P Q) hε hε1)

end Upper

/-! ### Mutual information as CMI with a trivial conditioning variable -/

section MI

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Embed `P_{XY}` as `P_{XYZ}` with trivial `Z`. -/
noncomputable def withUnit (P : ProbDist (α × β)) : ProbDist (α × β × Unit) :=
  P.map (fun t => (t.1, t.2, ()))

lemma shannonEntropy_const {T : Type*} [Fintype T] (R : ProbDist T) :
    shannonEntropy (R.map (fun _ => ())) = 0 := by
  unfold shannonEntropy
  simp only [Fintype.univ_punit, Finset.sum_singleton]
  have : (R.map (fun _ => ())).pmf () = 1 := by
    rw [map_pmf_eq_push]; unfold push; simp [R.sum_one]
  rw [this, nplp_one]

lemma mutualInfo_eq_withUnit (P : ProbDist (α × β)) :
    mutualInfo P = condMutualInfo (withUnit P) := by
  unfold mutualInfo condMutualInfo withUnit
  simp only [map_comp_eq]
  have e1 : shannonEntropy (P.map ((fun t : α × β × Unit => (t.1, t.2.2)) ∘
      fun t : α × β => (t.1, t.2, ()))) = shannonEntropy P.fst := by
    rw [fst_eq_map_fst]
    have : ((fun t : α × β × Unit => (t.1, t.2.2)) ∘ fun t : α × β => (t.1, t.2, ())) =
        (fun a : α => (a, ())) ∘ Prod.fst := rfl
    rw [this, ← map_comp_eq]
    exact shannonEntropy_map_injective _ (fun a b h => by simpa using h)
  have e2 : shannonEntropy (P.map ((fun t : α × β × Unit => (t.2.1, t.2.2)) ∘
      fun t : α × β => (t.1, t.2, ()))) = shannonEntropy P.snd := by
    rw [snd_eq_map_snd]
    have : ((fun t : α × β × Unit => (t.2.1, t.2.2)) ∘ fun t : α × β => (t.1, t.2, ())) =
        (fun b : β => (b, ())) ∘ Prod.snd := rfl
    rw [this, ← map_comp_eq]
    exact shannonEntropy_map_injective _ (fun a b h => by simpa using h)
  have e3 : shannonEntropy (P.map ((fun t : α × β × Unit => t.2.2) ∘
      fun t : α × β => (t.1, t.2, ()))) = 0 := shannonEntropy_const P
  have e4 : shannonEntropy (P.map fun t : α × β => (t.1, t.2, ())) = shannonEntropy P :=
    shannonEntropy_map_injective _ (fun a b h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)
  rw [e1, e2, e3, e4]
  ring

lemma tvDistance_withUnit_le (P Q : ProbDist (α × β)) :
    tvDistance (withUnit P) (withUnit Q) ≤ tvDistance P Q :=
  tvDistance_map_le _ P Q

/-- **Theorem 2(1) for mutual information**: `|I(X;Y)_P - I(X;Y)_Q| ≤ min(log₂ d, 2h(ε) + ε log₂ d)`. -/
theorem mi_general [Nonempty α] [Nonempty β] (P Q : ProbDist (α × β)) {ε : ℝ}
    (hε : tvDistance P Q ≤ ε) (hε1 : ε ≤ 1) :
    |mutualInfo P - mutualInfo Q| ≤
      min (log2 (min (Fintype.card α) (Fintype.card β) : ℕ))
        (2 * binaryEntropy ε + ε * log2 (min (Fintype.card α) (Fintype.card β) : ℕ)) := by
  rw [mutualInfo_eq_withUnit, mutualInfo_eq_withUnit]
  exact cmi_general _ _ ((tvDistance_withUnit_le P Q).trans hε) hε1

end MI

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
