import InfoTheory.Problems.SecretKeyCapacityPublicDiscussion
import InfoTheory.Solutions.SecretKeyCapacityPublicDiscussionSupport.ConditionalTV
import InfoTheory.Solutions.SecretKeyCapacityPublicDiscussionSupport.Markovization

open InfoTheory InfoTheory.Bridge
open InfoTheory.Solutions.IntrinsicVsSecretKeyGap

namespace InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion

open InfoTheory.Problems.SecretKeyCapacityPublicDiscussion

private theorem pinsker_condIndep_sq {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (P : ProbDist (X × Y × Z)) :
    2 * tvDistance P (condIndepDist P) ^ 2 ≤ Real.log 2 * condMutualInfo P := by
  rw [condMutualInfo_eq_klDivergence]
  exact pinsker_inequality P _ (absCont_condIndepDist P)

private theorem tvDistance_condIndep_comparison {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (A A' : ProbDist (X × Y × Z))
    (hJ : A.map (fun v => v.2.2) = A'.map (fun v => v.2.2)) :
    tvDistance A' (condIndepDist A') ≤ tvDistance A (condIndepDist A) + 3 * tvDistance A A' := by
  have hfirst := tvDistance_triangle A' A (condIndepDist A')
  rw [tvDistance_comm A' A] at hfirst
  have hsecond := tvDistance_triangle A (condIndepDist A) (condIndepDist A')
  have hthird := tvDistance_condIndepDist_le A A' hJ
  linarith only [hfirst, hsecond, hthird]

private theorem cost_ge_of_distances {x t a b : ℝ}
    (hsum : (1 : ℝ) / 108 ≤ x + 3 * t)
    (hx : 2 * x ^ 2 ≤ Real.log 2 * a) (ht : 2 * t ^ 2 ≤ Real.log 2 * b) :
    1 / (58320 * Real.log 2) ≤ a + b := by
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 108) hsum 2
  have hcauchy : (x + 3 * t) ^ 2 ≤ 10 * (x ^ 2 + t ^ 2) := by
    nlinarith only [sq_nonneg (3 * x - t)]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hx, ht, hsq.trans hcauchy]

private theorem cost_ge_of_condIndep {X Y Z U J : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype J]
    (R : ProbDist (U × (X × Y) × Z)) (A A' : ProbDist (X × Y × J))
    (hchange : tvDistance A A' ≤ tvDistance R (condIndepDist R))
    (hJ : A.map (fun v => v.2.2) = A'.map (fun v => v.2.2))
    (hlower : (1 : ℝ) / 108 ≤ tvDistance A' (condIndepDist A')) :
    1 / (58320 * Real.log 2) ≤ condMutualInfo A + condMutualInfo R := by
  have hsum : (1 : ℝ) / 108 ≤
      tvDistance A (condIndepDist A) + 3 * tvDistance R (condIndepDist R) := calc
    _ ≤ tvDistance A' (condIndepDist A') := hlower
    _ ≤ tvDistance A (condIndepDist A) + 3 * tvDistance A A' :=
      tvDistance_condIndep_comparison A A' hJ
    _ ≤ _ := add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left hchange (by norm_num : (0 : ℝ) ≤ 3))
  exact cost_ge_of_distances hsum (pinsker_condIndep_sq A) (pinsker_condIndep_sq R)

/-- Uniform in both auxiliary alphabet sizes. Decouple the first auxiliary given
Eve's observation, then apply the known distance bound to the resulting degradation. -/
private theorem pgr_auxiliary_cost_ge {kU kJ : ℕ}
    (Q : ProbDist ((Fin 2 × Fin 2 × Fin 3) × Fin kU)) (hQ : Q.fst = ivskP)
    (W : DMC (Fin 3 × Fin kU) (Fin kJ)) :
    1 / (58320 * Real.log 2) ≤
      condMutualInfo (degrade (combineSide (auxOrder Q)) W) + condMutualInfo (auxOrder Q) := by
  let R := auxOrder Q
  let A := degrade (combineSide R) W
  let A' := degrade (combineSide (condIndepDist R)) W
  obtain ⟨W', hW'⟩ := degrade_markov_witness Q hQ W
  have hlower : (1 : ℝ) / 108 ≤ tvDistance A' (condIndepDist A') :=
    ivsk_tv_bound W' A' hW'
  have hchange : tvDistance A A' ≤ tvDistance R (condIndepDist R) :=
    (tvDistance_degrade_le (combineSide R) (combineSide (condIndepDist R)) W).trans
      (auxOrder_tv_le R (condIndepDist R))
  exact cost_ge_of_condIndep R A A' hchange (degrade_markov_third_eq Q W) hlower

private def constantChannel (Z : Type*) [Fintype Z] : DMC Z (Fin 1) where
  trans _ _ := 1
  nonneg _ _ := zero_le_one
  sum_one _ := by simp

private theorem pgr_auxiliary_ge {kU : ℕ}
    (Q : ProbDist ((Fin 2 × Fin 2 × Fin 3) × Fin kU)) (hQ : Q.fst = ivskP) :
    1 / (58320 * Real.log 2) ≤
      intrinsicInfo (combineSide (auxOrder Q)) + condMutualInfo (auxOrder Q) := by
  apply sub_le_iff_le_add.mp
  unfold intrinsicInfo
  apply le_csInf
  · exact ⟨_, 1, constantChannel _, rfl⟩
  · rintro r ⟨kJ, W, hr⟩
    dsimp only at hr
    rw [hr]
    exact sub_le_iff_le_add.mpr (pgr_auxiliary_cost_ge Q hQ W)

private def addTrivialAuxiliary {X : Type*} [Fintype X] (P : ProbDist X) :
    ProbDist (X × Fin 1) where
  pmf t := P.pmf t.1
  nonneg t := P.nonneg t.1
  sum_one := by simp [Fintype.sum_prod_type, P.sum_one]

/-- The PGR source keeps the entropy-penalty bound strictly positive. -/
theorem pgr_bound_ge : 1 / (58320 * Real.log 2) ≤ gohariAnantharamBound ivskP := by
  unfold gohariAnantharamBound
  apply le_csInf
  · refine ⟨_, 1, addTrivialAuxiliary ivskP, ?_, rfl⟩
    apply InfoTheory.Known.Operational.probDist_eq_of_pmf
    intro s
    simp [ProbDist.fst, addTrivialAuxiliary]
  · rintro r ⟨kU, Q, hQ, rfl⟩
    rw [← combineSide_auxOrder Q]
    exact pgr_auxiliary_ge Q hQ

/-- The PGR source has zero operational key rate and positive entropy-penalty bound. -/
theorem disproof : ¬ InfoTheory.Problems.SecretKeyCapacityPublicDiscussion.Statement := by
  intro h
  have heq := h 2 2 3 ivskP (by decide) (by decide) (by decide)
  rw [ivsk_secretKeyCapacity_eq_zero] at heq
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact (not_le_of_gt (by positivity : (0 : ℝ) < 1 / (58320 * Real.log 2)))
    (heq ▸ pgr_bound_ge)

end InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion
