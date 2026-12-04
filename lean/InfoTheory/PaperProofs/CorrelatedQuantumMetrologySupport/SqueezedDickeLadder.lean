import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedDickeOperators

/-! Adjacent-shell spin transitions from exact bit counting in the
positive Y basis. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {m : ℕ}

private theorem positiveSites_flip_true (x : LogicalBits m) (i : Fin m) (hi : x i=true) :
    logicalPlusSites (logicalSpinFlip i x) = (logicalPlusSites x).erase i := by
  ext j
  by_cases h : j=i
  · subst j; simp [logicalPlusSites,logicalSpinFlip,hi]
  · simp only [logicalPlusSites,Finset.mem_erase,Finset.mem_insert,Finset.mem_filter,
      Finset.mem_univ,true_and]
    simp [logicalSpinFlip,h]

private theorem positiveSites_flip_false (x : LogicalBits m) (i : Fin m) (hi : x i=false) :
    logicalPlusSites (logicalSpinFlip i x) = insert i (logicalPlusSites x) := by
  ext j
  by_cases h : j=i
  · subst j; simp [logicalPlusSites,logicalSpinFlip,hi]
  · simp only [logicalPlusSites,Finset.mem_erase,Finset.mem_insert,Finset.mem_filter,
      Finset.mem_univ,true_and]
    simp [logicalSpinFlip,h]

private theorem dickeWeight_flip_true (x : LogicalBits m) (i : Fin m) (hi : x i=true) :
    logicalDickeWeight (logicalSpinFlip i x) + 1 = logicalDickeWeight x := by
  rw [logicalDickeWeight,logicalDickeWeight,positiveSites_flip_true x i hi,Finset.card_erase_add_one]
  simp [logicalPlusSites,hi]

private theorem dickeWeight_flip_false (x : LogicalBits m) (i : Fin m) (hi : x i=false) :
    logicalDickeWeight (logicalSpinFlip i x) = logicalDickeWeight x + 1 := by
  rw [logicalDickeWeight,logicalDickeWeight,positiveSites_flip_false x i hi,Finset.card_insert_of_notMem]
  simp [logicalPlusSites,hi]

private theorem logicalPauliX_mulVec (i : Fin m) (ψ : LogicalBits m → ℂ) (x : LogicalBits m) :
    (logicalPauliX i).mulVec ψ x = ψ (logicalSpinFlip i x) := by
  have hv (s : LogicalBits m) : logicalSpinFlip i (logicalSpinFlip i s) = s := by
    funext j
    by_cases h : j=i
    · subst j; simp [logicalSpinFlip]
    · simp [logicalSpinFlip,Function.update_of_ne h]
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single (logicalSpinFlip i x)]
  · simp [logicalPauliX,hv]
  · intro y _ hy
    have h : x ≠ logicalSpinFlip i y := by
      intro he
      apply hy
      rw [he,hv]
    simp [logicalPauliX,h]
  · simp

/-- The upward collective X action on the next higher Dicke shell. Each
positive site is a distinct edge to the preceding shell. -/
theorem logicalJx_mulVec_dicke_up (k : ℕ) (x : LogicalBits m) (hx : logicalDickeWeight x=k+1) :
    logicalJx.mulVec (logicalDickeVector k) x = (k+1:ℂ)/2 * (Real.sqrt (m.choose k) : ℂ)⁻¹ := by
  have hi (i : Fin m) :
      logicalDickeWeight (logicalSpinFlip i x)=k ↔ x i=true := by
    cases h : x i
    · have H := dickeWeight_flip_false x i h
      rw [hx] at H
      simp [H] <;> omega
    · have H := dickeWeight_flip_true x i h
      rw [hx] at H
      simp [H] <;> omega
  rw [logicalJx,Matrix.smul_mulVec,Matrix.sum_mulVec]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,logicalPauliX_mulVec,logicalDickeVector,hi]
  rw [← Finset.sum_filter]
  change (1/2:ℂ) * ∑ i ∈ logicalPlusSites x, (Real.sqrt (m.choose k) : ℂ)⁻¹ = _
  rw [Finset.sum_const,nsmul_eq_mul]
  change (1/2:ℂ) * ((logicalDickeWeight x:ℂ) * (Real.sqrt (m.choose k) : ℂ)⁻¹) = _
  rw [hx,Nat.cast_add,Nat.cast_one]
  ring

/-- The unnormalized upward-shell coefficient expressed by the exact
binomial shell sizes. -/
theorem logicalDicke_upward_X_overlap (k : ℕ) :
    (∑ x, star (logicalDickeVector (m := m) (k+1) x) * logicalJx.mulVec (logicalDickeVector k) x) =
      (m.choose (k+1):ℂ) * (Real.sqrt (m.choose (k+1)) : ℂ)⁻¹ *
        ((k+1:ℂ)/2 * (Real.sqrt (m.choose k) : ℂ)⁻¹) := by
  classical
  have he (x : LogicalBits m) : star (logicalDickeVector (m := m) (k+1) x) =
      if logicalDickeWeight x=k+1 then star (Real.sqrt (m.choose (k+1)) : ℂ)⁻¹ else 0 := by
    by_cases h : logicalDickeWeight x=k+1 <;> simp [logicalDickeVector,h]
  simp only [he,ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  let S := Finset.univ.filter fun x : LogicalBits m => logicalDickeWeight x=k+1
  have hcard : S.card = m.choose (k+1) := logicalDickeShell_card (m := m) (k+1)
  let c := star (Real.sqrt (m.choose (k+1)) : ℂ)⁻¹ *
    ((k+1:ℂ)/2 * (Real.sqrt (m.choose k) : ℂ)⁻¹)
  have h : ∑ x ∈ S, star (Real.sqrt (m.choose (k+1)) : ℂ)⁻¹ * logicalJx.mulVec (logicalDickeVector k) x =
      ∑ _x ∈ S, c := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [logicalJx_mulVec_dicke_up k x (Finset.mem_filter.1 hx).2]
  rw [h,Finset.sum_const,hcard,nsmul_eq_mul]
  simp [c,star_inv₀,Complex.star_def,mul_assoc]

/-- The exact upward collective spin ladder coefficient in the phase
convention used by the raised-cosine input. -/
theorem logicalDicke_upward_X_ladder (k : ℕ) (hk : k < m) :
    (∑ x, star (logicalDickeVector (m := m) (k+1) x) * logicalJx.mulVec (logicalDickeVector k) x) =
      (Real.sqrt (((m:ℝ)-(k:ℝ))*(k+1))/2 : ℝ) := by
  rw [logicalDicke_upward_X_overlap]
  let A : ℝ := m.choose (k+1)
  let B : ℝ := m.choose k
  let q : ℝ := (k:ℝ)+1
  let r : ℝ := (m:ℝ)-(k:ℝ)
  have hA : 0 < A := by dsimp [A]; exact_mod_cast Nat.choose_pos (show k+1 ≤ m by omega)
  have hB : 0 < B := by dsimp [B]; exact_mod_cast Nat.choose_pos hk.le
  have hq : 0 < q := by dsimp [q]; positivity
  have hr : 0 < r := by dsimp [r]; exact sub_pos.2 (by exact_mod_cast hk)
  have hchoose : A*q = B*r := by
    have HH := congrArg ((↑) : ℕ → ℝ) (Nat.choose_succ_right_eq m k)
    simpa only [A,B,q,r,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk.le] using HH
  have hS : Real.sqrt A * q / Real.sqrt B = Real.sqrt (r*q) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
    rw [div_pow,mul_pow,Real.sq_sqrt hA.le,Real.sq_sqrt hB.le,Real.sq_sqrt (by positivity)]
    apply (div_eq_iff hB.ne').2
    rw [pow_two,← mul_assoc,hchoose]
    ring
  have hh : A * (Real.sqrt A)⁻¹ = Real.sqrt A := by
    rw [← div_eq_mul_inv,div_eq_iff (Real.sqrt_pos.2 hA).ne',← pow_two,Real.sq_sqrt hA.le]
  have he : A*(Real.sqrt A)⁻¹*(q/2*(Real.sqrt B)⁻¹) = Real.sqrt (r*q)/2 := by
    rw [hh,← hS]
    ring
  simpa only [A,B,q,r,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_natCast] using congrArg Complex.ofReal he

/-- The collective X operator has no matrix entry between nonadjacent
Dicke shells. -/
theorem logicalDicke_X_overlap_zero (k l : ℕ) (hkl : k+1 ≠ l) (hlk : l+1 ≠ k) :
    (∑ x, star (logicalDickeVector (m := m) l x) * logicalJx.mulVec (logicalDickeVector k) x) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : logicalDickeWeight x=l
  · rw [logicalJx,Matrix.smul_mulVec,Matrix.sum_mulVec]
    simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,logicalPauliX_mulVec]
    have hn (i : Fin m) : logicalDickeWeight (logicalSpinFlip i x) ≠ k := by
      intro he
      cases h : x i
      · have H := dickeWeight_flip_false x i h
        rw [hx,he] at H
        exact hlk H.symm
      · have H := dickeWeight_flip_true x i h
        rw [hx,he] at H
        exact hkl H
    simp [logicalDickeVector,hn]
  · simp [logicalDickeVector,hx]

private theorem logicalPauliX_isHermitian (i : Fin m) : (logicalPauliX i).IsHermitian := by
  have hv (x : LogicalBits m) : logicalSpinFlip i (logicalSpinFlip i x) = x := by
    funext j; by_cases h : j=i
    · subst j; simp [logicalSpinFlip]
    · simp [logicalSpinFlip,Function.update_of_ne h]
  ext x y
  simp only [Matrix.conjTranspose_apply,logicalPauliX,Matrix.of_apply]
  by_cases h : y = logicalSpinFlip i x
  · have h' : x = logicalSpinFlip i y := by rw [h,hv]
    simp only [if_pos h,if_pos h',star_one]
  · have h' : x ≠ logicalSpinFlip i y := by intro he; exact h (by rw [he,hv])
    simp only [if_neg h,if_neg h',star_zero]

/-- The finite collective X observable is Hermitian. -/
theorem logicalJx_isHermitian : (logicalJx (m := m)).IsHermitian := by
  change (logicalJx (m := m))ᴴ = _
  simp only [logicalJx,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,star_div₀,star_one,
    star_ofNat,(logicalPauliX_isHermitian _).eq]

/-- The exact downward spin ladder coefficient has the same positive
value as its upward transpose entry. -/
theorem logicalDicke_downward_X_ladder (k : ℕ) (hk : k < m) :
    (∑ x, star (logicalDickeVector (m := m) k x) * logicalJx.mulVec (logicalDickeVector (k+1)) x) =
      (Real.sqrt (((m:ℝ)-(k:ℝ))*(k+1))/2 : ℝ) := by
  let U := logicalDickeVector (m := m) k
  let V := logicalDickeVector (m := m) (k+1)
  have hU := logicalDicke_upward_X_ladder (m := m) k hk
  have hh := congrArg star hU
  change star (star V ⬝ᵥ logicalJx.mulVec U) = _ at hh
  rw [← Matrix.star_dotProduct,Matrix.star_mulVec,logicalJx_isHermitian.eq,
    ← Matrix.dotProduct_mulVec] at hh
  simpa only [U,V,dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_ofReal] using hh

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
