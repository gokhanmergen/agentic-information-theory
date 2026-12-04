import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliSyndromeRecovery

/-! At every saturated box direction an ancilla-free complementary
pair has the same compressions whenever there are at least three
probes. A product of two Pauli jumps cannot connect the two strings. -/

open InfoTheory
open scoped BigOperators Matrix ComplexOrder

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

private theorem saturatedPauliWord_negWeight (w : Fin n → ℝ) (hw : ∀ i, |w i| = 1) (b : Bool) :
    (fun i => decide (0 ≤ (if b then -w else w) i)) = saturatedPauliWord w b := by
  funext i
  cases b
  · rfl
  · have hn : w i ≠ 0 := by intro h; simpa [h] using hw i
    rcases lt_or_gt_of_ne hn with h | h
    · simp [saturatedPauliWord,neg_nonneg.mpr h.le,not_le.mpr h]
    · simp [saturatedPauliWord,h.le,not_le.mpr (neg_neg_of_pos h)]

/-- Every one- or two-local expression has the same compressed matrix in
both the ancilla-free and tagged codes at a vertex of the box. -/
theorem ancillaFreePauliCode_compression_eq_tagged (w : Fin n → ℝ) (hn : 3 ≤ n)
    (hw : ∀ i, |w i| = 1) (O : LogicalOperator n) (hO : PauliSupportAtMost 2 O) :
    (ancillaFreePauliCode w)ᴴ*O*ancillaFreePauliCode w =
      (productPurificationCode w)ᴴ*appendPurifyingIdentity w O*productPurificationCode w := by
  classical
  ext b c
  rw [productPurificationCode_compression w (fun i => (hw i).le)]
  by_cases e : b=c
  · subst c
    rw [if_pos rfl,ancillaFreePauliCode_apply_compression]
    have hf (i : Fin n) : |(if b then -w else w) i|=1 := by cases b <;> simp [hw i]
    simp_rw [spinProductWeight_eq_indicator_of_saturated _ hf,saturatedPauliWord_negWeight w hw b]
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one,Complex.ofReal_zero,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
  · rw [if_neg e,ancillaFreePauliCode_offdiag w hn O hO b c e]

private theorem physicalPauliJumps_hermitian_support
    {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (k : KX ⊕ KY ⊕ KZ) :
    (physicalPauliJumps X Y Z k).IsHermitian ∧ PauliSupportAtMost 1 (physicalPauliJumps X Y Z k) := by
  rcases k with k | (k | k)
  · exact ⟨spinPauliJump_isHermitian .x _,spinPauliJump_support .x _⟩
  · exact ⟨spinPauliJump_isHermitian .y _,spinPauliJump_support .y _⟩
  · exact ⟨spinPauliJump_isHermitian .z _,spinPauliJump_support .z _⟩

private theorem pauliSupportAtMost_mono {r q : ℕ} (hr : r ≤ q) {O : LogicalOperator n}
    (hO : PauliSupportAtMost r O) : PauliSupportAtMost q O :=
  fun s t h => hO s t (hr.trans_lt h)

set_option maxHeartbeats 650000 in
/-- At a saturated feasible direction on at least three probes, the
ancilla-free code realizes the same fixed CPTP recovery and exact
logical dephasing generator as the tagged code. -/
theorem ancillaFreePauliCode_has_recovery
    {d : ℕ} {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (w g : Fin n → ℝ) (hw : ∀ i, |w i| = 1) (hn : 3 ≤ n)
    (hxy : ∀ (k : KX) (l : KY), ∑ i, X i k*Y i l*w i=0)
    (e : LogicalBits n ≃ Fin d) :
    let V := ancillaFreePauliCode w
    let H := spinPauliJump .z g
    let J := physicalPauliJumps X Y Z
    ∃ D : QuantumChannel d 2,
      (∀ ρ : Matrix Bool Bool ℂ,
        D.applyMat (Matrix.reindex e e (V*ρ*Vᴴ)) =
          Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm ρ) ∧
      ∀ (ω : ℝ) (ρ : Matrix Bool Bool ℂ),
        D.applyMat (Matrix.reindex e e (matrixLindbladian H J ω (V*ρ*Vᴴ))) =
          Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm
            (logicalDephasingGenerator (∑ i, g i*w i) (∑ k, (∑ i, Z i k*w i)^2) ω ρ) := by
  classical
  dsimp only
  let J := physicalPauliJumps X Y Z
  let V := ancillaFreePauliCode w
  let U := productPurificationCode w
  let A := appendPurifyingIdentity w
  let a : KX ⊕ KY ⊕ KZ → ℝ := pauliLogicalCoefficient Z w
  let G : Matrix (KX ⊕ KY ⊕ KZ) (KX ⊕ KY ⊕ KZ) ℂ := Matrix.of fun k l =>
    boxProbeExpectation w (J k*J l)-(a k:ℂ)*(a l:ℂ)
  have hbox (i : Fin n) : |w i| ≤ 1 := (hw i).le
  have hv : Vᴴ*V=1 := ancillaFreePauliCode_isometry w (by omega)
  have hu : Uᴴ*U=1 := productPurificationCode_isometry w hbox
  have hSupport (k : KX ⊕ KY ⊕ KZ) : PauliSupportAtMost 1 (J k) :=
    (physicalPauliJumps_hermitian_support X Y Z k).2
  have hHerm (k : KX ⊕ KY ⊕ KZ) : (J k).IsHermitian :=
    (physicalPauliJumps_hermitian_support X Y Z k).1
  have hH : Vᴴ*spinPauliJump .z g*V = ((∑ i, g i*w i:ℝ):ℂ) • purificationLogicalZ := by
    rw [ancillaFreePauliCode_compression_eq_tagged w hn hw _
      (pauliSupportAtMost_mono (by omega : 1 ≤ 2) (spinPauliJump_support .z g))]
    exact productPurificationCode_longitudinal_compression w g hbox
  have hJ (k : KX ⊕ KY ⊕ KZ) : Vᴴ*J k*V=(a k:ℂ) • purificationLogicalZ := by
    rw [ancillaFreePauliCode_compression_eq_tagged w hn hw _
      (pauliSupportAtMost_mono (by omega : 1 ≤ 2) (hSupport k))]
    exact productPurificationCode_pauli_compression X Y Z w hbox k
  have hG (k l : KX ⊕ KY ⊕ KZ) : (codeLeakage V (J k))ᴴ*codeLeakage V (J l)=G k l • 1 := by
    have hpair : PauliSupportAtMost 2 ((J k)ᴴ*J l) := by
      rw [(hHerm k).eq]
      exact pauliSupportAtMost_mul 1 1 (J k) (J l) (hSupport k) (hSupport l)
    have hadj : PauliSupportAtMost 2 ((J k)ᴴ) := by
      rw [(hHerm k).eq]
      exact pauliSupportAtMost_mono (by omega : 1 ≤ 2) (hSupport k)
    have h := productPurificationCode_leakage_gram X Y Z w hbox hxy k l
    rw [codeLeakage_gram V hv,ancillaFreePauliCode_compression_eq_tagged w hn hw _ hpair,
      ancillaFreePauliCode_compression_eq_tagged w hn hw _ hadj,
      ancillaFreePauliCode_compression_eq_tagged w hn hw _
        (pauliSupportAtMost_mono (by omega : 1 ≤ 2) (hSupport l))]
    change Uᴴ*A ((J k)ᴴ*J l)*U - (Uᴴ*A ((J k)ᴴ)*U)*(Uᴴ*A (J l)*U) = _
    dsimp only [A]
    rw [appendPurifyingIdentity_mul,← appendPurifyingIdentity_conjTranspose,← codeLeakage_gram U hu]
    exact h
  have hPos : G.PosSemidef := productPurificationCode_leakage_gram_posSemidef X Y Z w hbox hxy
  have hz : (∑ k, (a k)^2) = ∑ k, (∑ i, Z i k*w i)^2 := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [a,pauliLogicalCoefficient]
  rw [← hz]
  exact exists_syndromeDecoder_logicalDephasing e V hv (spinPauliJump .z g)
    (spinPauliJump_isHermitian .z g) J _ a G hPos hH hJ hG

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
