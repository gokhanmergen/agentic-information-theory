import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliSpan

/-! Exact purification of the box product weights with one noiseless
qubit per genuinely fractional coordinate, plus an optional code tag. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ}

/-- Only fractional coordinates have a purification bit. -/
abbrev FractionalSite (w : Fin n → ℝ) := {i : Fin n // |w i| < 1}

abbrev PurificationBits (w : Fin n → ℝ) := FractionalSite w → Bool

/-- The purification partner of a computational string retains exactly
the bits at fractional coordinates. -/
def purificationRestriction (w : Fin n → ℝ) (s : LogicalBits n) : PurificationBits w :=
  fun i => s i

/-- The positive root of the product weight, with its purifying bits
fixed to the computational string. -/
def boxPurification (w : Fin n → ℝ) (s : LogicalBits n) (a : PurificationBits w) : ℂ :=
  open Classical in
  if a=purificationRestriction w s then (Real.sqrt (spinProductWeight w s):ℂ) else 0

private theorem purificationRestriction_inj_on_support
    (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1) {s t : LogicalBits n}
    (hs : spinProductWeight w s ≠ 0) (ht : spinProductWeight w t ≠ 0)
    (he : purificationRestriction w s = purificationRestriction w t) : s=t := by
  ext i
  by_cases hi : |w i| < 1
  · exact congrFun he ⟨i,hi⟩
  · exact spinProductWeight_saturated_agree w s t i (le_antisymm (hw i) (le_of_not_gt hi)) hs ht

/-- Tracing out only the fractional qubits yields exactly the diagonal
product density matrix, including every saturated boundary case. -/
theorem boxPurification_partialTrace (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1) (s t : LogicalBits n) :
    (∑ a : PurificationBits w, boxPurification w s a * star (boxPurification w t a)) =
      if s=t then (spinProductWeight w s:ℂ) else 0 := by
  classical
  by_cases hst : s=t
  · subst t
    rw [if_pos rfl,Finset.sum_eq_single (purificationRestriction w s)]
    · simp only [boxPurification,ite_true,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul]
      rw [← pow_two, Real.sq_sqrt (spinProductWeight_nonneg w hw s)]
    · intro a _ ha
      simp [boxPurification,ha]
    · simp
  · rw [if_neg hst]
    by_cases hs : spinProductWeight w s=0
    · simp [boxPurification,hs]
    by_cases ht : spinProductWeight w t=0
    · simp [boxPurification,ht]
    have hne : purificationRestriction w s ≠ purificationRestriction w t :=
      fun he => hst (purificationRestriction_inj_on_support w hw hs ht he)
    apply Finset.sum_eq_zero
    intro a _
    by_cases haq : a=purificationRestriction w s
    · have he : a ≠ purificationRestriction w t := fun h => hne (haq.symm.trans h)
      simp [boxPurification,he]
    · simp [boxPurification,haq]

/-- The reflected probability purification retains the same ancillary
bits as the initial codeword. -/
def reflectedBoxPurification (w : Fin n → ℝ) (s : LogicalBits n) (a : PurificationBits w) : ℂ :=
  boxPurification w (fun i => !(s i)) a

/-- The second codeword has exactly the product law with all the
spatial weights negated. -/
theorem reflectedBoxPurification_partialTrace (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (s t : LogicalBits n) :
    (∑ a : PurificationBits w, reflectedBoxPurification w s a * star (reflectedBoxPurification w t a)) =
      if s=t then (spinProductWeight (-w) s:ℂ) else 0 := by
  classical
  unfold reflectedBoxPurification
  rw [boxPurification_partialTrace w hw]
  rw [spinProductWeight_neg]
  have he : (fun i => !(s i)) = (fun i => !(t i)) ↔ s=t := by
    constructor
    · intro h
      ext i
      have H := congrArg Bool.not (congrFun h i)
      simpa using H
    · rintro rfl; rfl
  simp [he]

/-- The number of ancillary qubits is the number of fractional sites
plus one for the orthogonal tag. -/
theorem productPurification_ancillary_qubits (w : Fin n → ℝ) :
    Fintype.card (FractionalSite w) + 1 ≤ n+1 := by
  classical
  have h := Fintype.card_le_of_injective (Subtype.val : FractionalSite w → Fin n) Subtype.val_injective
  simpa only [Fintype.card_fin] using Nat.add_le_add_right h 1

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
