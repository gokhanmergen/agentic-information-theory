import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.ProductPurificationLeakage

/-! At every saturated box direction an ancilla-free complementary
pair has the same compressions whenever there are at least three
probes. A product of two Pauli jumps cannot connect the two strings. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ}

private theorem logicalDisagreement_triangle (s u t : LogicalBits n) :
    logicalDisagreement s t ≤ logicalDisagreement s u + logicalDisagreement u t := by
  unfold logicalDisagreement
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  have he : s i ≠ t i := (Finset.mem_filter.1 hi).2
  rw [Finset.mem_union]
  by_cases h : s i = u i
  · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ i, fun ht => he (h.trans ht)⟩)
  · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ i,h⟩)

private theorem logicalDisagreement_flip_one (i : Fin n) (s : LogicalBits n) :
    logicalDisagreement (logicalSpinFlip i s) s ≤ 1 := by
  unfold logicalDisagreement
  let A : Finset (Fin n) := {i}
  have h : (Finset.univ.filter fun j => logicalSpinFlip i s j ≠ s j) ⊆ A := by
    intro j hj
    by_cases hji : j=i
    · simp [A,hji]
    · exact False.elim ((Finset.mem_filter.1 hj).2 (by
        simp [logicalSpinFlip,Function.update_of_ne hji]))
  simpa [A] using Finset.card_le_card h

private theorem logicalDisagreement_same (s : LogicalBits n) : logicalDisagreement s s = 0 := by
  simp [logicalDisagreement]

/-- A matrix has zero entries between strings whose disagreement count
exceeds the given number of local Pauli factors. -/
def PauliSupportAtMost (r : ℕ) (O : LogicalOperator n) : Prop :=
  ∀ s t, r < logicalDisagreement s t → O s t=0

theorem pauliSupportAtMost_mul (r q : ℕ) (O B : LogicalOperator n)
    (hO : PauliSupportAtMost r O) (hB : PauliSupportAtMost q B) :
    PauliSupportAtMost (r+q) (O*B) := by
  intro s t hst
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro u _
  by_cases h : r < logicalDisagreement s u
  · rw [hO s u h,zero_mul]
  · have ht : q < logicalDisagreement u t := by
      have ht := logicalDisagreement_triangle s u t
      omega
    rw [hB u t ht,mul_zero]

/-- Any spatially correlated jump is supported on entries that
disagree at no more than one site. -/
theorem spinPauliJump_support (a : SpinAxis) (v : Fin n → ℝ) :
    PauliSupportAtMost 1 (spinPauliJump a v) := by
  intro s t hst
  simp only [spinPauliJump,Matrix.sum_apply,Matrix.smul_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hf : s ≠ logicalSpinFlip i t := by
    intro he
    rw [he] at hst
    exact (not_lt_of_ge (logicalDisagreement_flip_one i t)) hst
  have he : s ≠ t := by
    intro he
    rw [he,logicalDisagreement_same] at hst
    omega
  cases a
  · simp [spinPauli_x,logicalPauliX,hf]
  · simp [spinPauli_y,logicalPauliY,hf]
  · simp [spinPauli_z,he]

/-- The signed computational word determined by a saturated box direction. -/
def saturatedPauliWord (w : Fin n → ℝ) (b : Bool) : LogicalBits n :=
  fun i => if b then !(decide (0 ≤ w i)) else decide (0 ≤ w i)

/-- Without any retained ancilla, encode the two symbols into a
computational word and its complement. -/
def ancillaFreePauliCode (w : Fin n → ℝ) : Matrix (LogicalBits n) Bool ℂ :=
  open Classical in
  Matrix.of fun s b => if s = saturatedPauliWord w b then 1 else 0

private theorem ancillaFreePauliCode_apply_compression (w : Fin n → ℝ)
    (O : LogicalOperator n) (b c : Bool) :
    ((ancillaFreePauliCode w)ᴴ * O * ancillaFreePauliCode w) b c =
      O (saturatedPauliWord w b) (saturatedPauliWord w c) := by
  classical
  rw [Matrix.mul_assoc,Matrix.mul_apply,Finset.sum_eq_single (saturatedPauliWord w b)]
  · simp only [Matrix.conjTranspose_apply,ancillaFreePauliCode,Matrix.of_apply,ite_true,star_one,one_mul]
    rw [Matrix.mul_apply,Finset.sum_eq_single (saturatedPauliWord w c)]
    · simp [ancillaFreePauliCode]
    · intro s _ hs; simp [ancillaFreePauliCode,hs]
    · simp
  · intro s _ hs; simp [ancillaFreePauliCode,hs]
  · simp

private theorem saturatedPauliWord_disagreement (w : Fin n → ℝ) (b c : Bool) (hbc : b ≠ c) :
    logicalDisagreement (saturatedPauliWord w b) (saturatedPauliWord w c) = n := by
  have h (i : Fin n) : saturatedPauliWord w b i ≠ saturatedPauliWord w c i := by
    cases b <;> cases c <;> simp [saturatedPauliWord] at hbc ⊢
  simp [logicalDisagreement,h]

/-- For at least three sites, an operator supported on changes of at
most two sites has exactly zero off-diagonal code compression. -/
theorem ancillaFreePauliCode_offdiag (w : Fin n → ℝ) (hn : 3 ≤ n)
    (O : LogicalOperator n) (hO : PauliSupportAtMost 2 O) (b c : Bool) (hbc : b ≠ c) :
    ((ancillaFreePauliCode w)ᴴ * O * ancillaFreePauliCode w) b c = 0 := by
  rw [ancillaFreePauliCode_apply_compression]
  apply hO
  rw [saturatedPauliWord_disagreement w b c hbc]
  omega

/-- The ancilla-free complementary code is an isometry whenever
there is at least one physical site. -/
theorem ancillaFreePauliCode_isometry (w : Fin n → ℝ) (hn : 0 < n) :
    (ancillaFreePauliCode w)ᴴ * ancillaFreePauliCode w = 1 := by
  ext b c
  have H := ancillaFreePauliCode_apply_compression w 1 b c
  rw [Matrix.mul_one] at H
  by_cases h : b=c
  · simpa [h,Matrix.one_apply] using H
  · have hword : saturatedPauliWord w b ≠ saturatedPauliWord w c := by
      intro he
      have ha := saturatedPauliWord_disagreement w b c h
      rw [he,logicalDisagreement_same] at ha
      omega
    simpa [h,hword,Matrix.one_apply] using H

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
