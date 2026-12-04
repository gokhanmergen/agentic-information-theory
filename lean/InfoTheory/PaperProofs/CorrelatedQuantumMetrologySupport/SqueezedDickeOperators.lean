import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedDicke

/-! The local eigenvector identities in the tensored Y basis and their
collective-spin consequences. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {m : ℕ}

private theorem yBasisEntry_flip (x y : Bool) : logicalYAxisEntry (!x) y = logicalYAxisEntry x (!y) := by
  cases x <;> cases y <;> simp [logicalYAxisEntry]

private theorem yBasisEntry_eigen (x y : Bool) :
    (Complex.I*(logicalSpinSign (!x):ℂ))*logicalYAxisEntry (!x) y =
      (logicalSpinSign y : ℂ)*logicalYAxisEntry x y := by
  cases x <;> cases y <;> simp [logicalYAxisEntry,logicalSpinSign,div_eq_mul_inv,← mul_assoc,Complex.I_mul_I]

private theorem axisFlip_apply (i j : Fin m) (s : LogicalBits m) :
    logicalSpinFlip i s j = if j=i then !(s j) else s j := by
  by_cases h : j=i
  · subst j; simp [logicalSpinFlip]
  · simp [logicalSpinFlip,Function.update_of_ne h,h]

private theorem axisFlip_involutive (i : Fin m) : Function.Involutive (logicalSpinFlip i) := by
  intro s
  funext j
  by_cases h : j=i <;> simp [axisFlip_apply,h]

/-- The rotation sends a logical one-body Y operator to the sitewise
diagonal sign in the eigenbasis. -/
theorem logicalPauliY_mul_YAxisRotation (i : Fin m) :
    logicalPauliY i * logicalYAxisRotation =
      logicalYAxisRotation * Matrix.diagonal (fun s => (logicalSpinSign (s i) : ℂ)) := by
  classical
  ext x y
  rw [Matrix.mul_diagonal,Matrix.mul_apply,Finset.sum_eq_single (logicalSpinFlip i x)]
  · have he := (axisFlip_involutive i x).symm
    simp only [logicalPauliY,Matrix.of_apply,if_pos he,logicalYAxisRotation]
    let f (j : Fin m) := logicalYAxisEntry (logicalSpinFlip i x j) (y j)
    let g (j : Fin m) := logicalYAxisEntry (x j) (y j)
    change (Complex.I * (logicalSpinSign (logicalSpinFlip i x i) : ℂ)) * (∏ j, f j) =
      (∏ j, g j) * (logicalSpinSign (y i) : ℂ)
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i),← mul_assoc]
    have hprod : (∏ j ∈ Finset.univ.erase i, f j) = ∏ j ∈ Finset.univ.erase i, g j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [f,g,axisFlip_apply,(Finset.mem_erase.1 hj).1]
    rw [hprod]
    dsimp only [f,g]
    rw [axisFlip_apply,if_pos rfl,yBasisEntry_eigen]
    ring
  · intro j _ hj
    have hn : x ≠ logicalSpinFlip i j := by
      intro h
      apply hj
      rw [h,axisFlip_involutive]
    simp [logicalPauliY,hn]
  · simp

/-- The X transition remains an unsigned neighboring flip in the Y
basis. The phase ordering is the one used for the Dicke states. -/
theorem logicalPauliX_mul_YAxisRotation (i : Fin m) :
    logicalPauliX i * logicalYAxisRotation = logicalYAxisRotation * logicalPauliX i := by
  classical
  ext x y
  rw [Matrix.mul_apply,Matrix.mul_apply]
  rw [Finset.sum_eq_single (logicalSpinFlip i x)]
  · rw [Finset.sum_eq_single (logicalSpinFlip i y)]
    · have he := (axisFlip_involutive i x).symm
      simp only [logicalPauliX,Matrix.of_apply,if_pos he,if_true,one_mul,mul_one,logicalYAxisRotation]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j=i
      · subst j; simp [axisFlip_apply,yBasisEntry_flip]
      · simp [axisFlip_apply,hj]
    · intro j _ hj; simp [logicalPauliX,hj]
    · simp
  · intro j _ hj
    have hn : x ≠ logicalSpinFlip i j := by
      intro h
      apply hj
      rw [h,axisFlip_involutive]
    simp [logicalPauliX,hn]
  · simp

/-- The collective Y generator is diagonal with eigenvalue one half of
the signed site count in the physical Y rotation. -/
theorem logicalJy_mul_YAxisRotation :
    (logicalJy (m := m))*logicalYAxisRotation = logicalYAxisRotation *
      Matrix.diagonal (fun s => (((logicalMagnetization s / 2 : ℝ)) : ℂ)) := by
  unfold logicalJy
  ext x y
  rw [Matrix.smul_mul,Matrix.smul_apply,Matrix.mul_diagonal]
  simp only [Matrix.sum_mul,Matrix.sum_apply,logicalPauliY_mul_YAxisRotation,Matrix.mul_diagonal,
    smul_eq_mul,← Finset.mul_sum,logicalMagnetization,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_ofNat]
  ring

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
