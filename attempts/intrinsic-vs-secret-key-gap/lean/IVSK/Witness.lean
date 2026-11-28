import IVSK.Basic

/-!
# IVSK.Witness — the Pauwels–Gisin–Renner source

`X, Y ∈ Fin 2`, `Z ∈ Fin 3` (`⊥ = 2`). A latent bit `L` has `P(L = 1 | x, y) = (x + y)/2`;
`Z` is `L` through BEC(1/2) and the virtual eavesdropper `J` is `L` through BSC(1/5).
`P(x, y, z) = p_XY(x, y) W_Z((x, y), z)` is PGR Table I (units of 1/36:
`M₀ = [[5,2],[2,0]]`, `M₁ = [[0,2],[2,5]]`, `M_⊥ = [[5,4],[4,5]]`).
-/

open scoped BigOperators

namespace InfoTheory.Attempts.IVSK

open InfoTheory InfoTheory.Bridge

/-- `P(L = 1 | x, y) = (x + y)/2`. -/
noncomputable def ivskPL (s : Fin 2 × Fin 2) : ℝ := ((s.1.val : ℝ) + (s.2.val : ℝ)) / 2

lemma ivskPL_nonneg (s : Fin 2 × Fin 2) : 0 ≤ ivskPL s := by
  unfold ivskPL; positivity

lemma ivskPL_le_one (s : Fin 2 × Fin 2) : ivskPL s ≤ 1 := by
  unfold ivskPL
  have h1 : (s.1.val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp s.1.isLt
  have h2 : (s.2.val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp s.2.isLt
  linarith

/-- `p_XY(x, y) = 5/18` on the diagonal, `4/18` off it. -/
noncomputable def ivskPXY (s : Fin 2 × Fin 2) : ℝ := if s.1 = s.2 then 5 / 18 else 4 / 18

lemma ivskPXY_nonneg (s : Fin 2 × Fin 2) : 0 ≤ ivskPXY s := by
  unfold ivskPXY; split_ifs <;> norm_num

/-- Eve's channel: `L` through an erasure channel with erasure probability `1/2`. -/
noncomputable def ivskWZ : DMC (Fin 2 × Fin 2) (Fin 3) where
  trans s := ![(1 - ivskPL s) / 2, ivskPL s / 2, 1 / 2]
  nonneg s a := by
    have h0 := ivskPL_nonneg s
    have h1 := ivskPL_le_one s
    fin_cases a <;> simp <;> linarith
  sum_one s := by simp [Fin.sum_univ_three]; ring

/-- The virtual eavesdropper's channel: `L` through a BSC(1/5) (output `2` unused). -/
noncomputable def ivskWJ : DMC (Fin 2 × Fin 2) (Fin 3) where
  trans s := ![4 / 5 * (1 - ivskPL s) + 1 / 5 * ivskPL s,
    1 / 5 * (1 - ivskPL s) + 4 / 5 * ivskPL s, 0]
  nonneg s a := by
    have h0 := ivskPL_nonneg s
    have h1 := ivskPL_le_one s
    fin_cases a <;> simp <;> linarith
  sum_one s := by simp [Fin.sum_univ_three]; ring

lemma ivskPXY_sum : ∑ s, ivskPXY s = 1 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, ivskPXY]; norm_num

/-- The witness source `P_{XYZ}`. -/
noncomputable def ivskP : ProbDist (Fin 2 × Fin 2 × Fin 3) where
  pmf t := ivskPXY (t.1, t.2.1) * ivskWZ.trans (t.1, t.2.1) t.2.2
  nonneg t := mul_nonneg (ivskPXY_nonneg _) (ivskWZ.nonneg _ _)
  sum_one := by
    have h := ivskPXY_sum
    rw [Fintype.sum_prod_type] at h
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only
    rw [← Finset.mul_sum, ivskWZ.sum_one, mul_one]

/-- `X` weights of the rank-one slices of `P_{XYJ}`. -/
noncomputable def ivskAlpha (x : Fin 2) (j : Fin 3) : ℝ :=
  ![![2 / 18, 1 / 18], ![1 / 18, 2 / 18], ![0, 0]] j x

/-- `Y` weights of the rank-one slices of `P_{XYJ}`. -/
noncomputable def ivskBeta (y : Fin 2) (j : Fin 3) : ℝ :=
  ![![2, 1], ![1, 2], ![0, 0]] j y

lemma ivskAlpha_nonneg (x : Fin 2) (j : Fin 3) : 0 ≤ ivskAlpha x j := by
  fin_cases x <;> fin_cases j <;> simp [ivskAlpha] <;> norm_num

lemma ivskBeta_nonneg (y : Fin 2) (j : Fin 3) : 0 ≤ ivskBeta y j := by
  fin_cases y <;> fin_cases j <;> simp [ivskBeta]

/-- Under the virtual eavesdropper, `X ⊥ Y | J`: every slice of `P_{XYJ}` has rank one. -/
lemma ivsk_rank_one (s : Fin 2 × Fin 2) (j : Fin 3) :
    ivskPXY s * ivskWJ.trans s j = ivskAlpha s.1 j * ivskBeta s.2 j := by
  obtain ⟨x, y⟩ := s
  fin_cases x <;> fin_cases y <;> fin_cases j <;>
    simp [ivskPXY, ivskWJ, ivskPL, ivskAlpha, ivskBeta] <;> norm_num

/-- The four rows of `Σ_z P(x, y, z) w_z`, used for the intrinsic-information bound. -/
lemma ivskP_mix (x y : Fin 2) (w : Fin 3 → ℝ) :
    ∑ z, ivskP.pmf (x, y, z) * w z =
      if x = 0 ∧ y = 0 then 5 / 36 * w 0 + 5 / 36 * w 2
      else if x = 1 ∧ y = 1 then 5 / 36 * w 1 + 5 / 36 * w 2
      else 1 / 18 * w 0 + 1 / 18 * w 1 + 1 / 9 * w 2 := by
  fin_cases x <;> fin_cases y <;>
    simp [Fin.sum_univ_three, ivskP, ivskPXY, ivskWZ, ivskPL] <;> ring

end InfoTheory.Attempts.IVSK
