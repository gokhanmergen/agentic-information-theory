import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.PrefixMoment

/-!
# Finite prefix likelihood restriction

A resampling bound and an order-(1+s) moment bound give a restriction
of the shuffled prefix row against a common reference law.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- Discard rows above the likelihood threshold. The reference may be a
uniform mixture containing the chosen product law with weight (1/F). -/
theorem prefix_restriction_of_moment {Y : Type*} [Fintype Y] {M : ℕ}
    (P V : ProbDist Y) (Q : ProbDist (Fin M → Y)) (Λ : (Fin M → Y) → ℝ)
    {A F T s H : ℝ} (hA : 0 < A) (hF : 0 < F) (hT : 0 < T) (hs : 0 ≤ s)
    (hV : ∀ y, 0 < V.pmf y) (hΛ : ∀ y, 0 ≤ Λ y ∧ Λ y ≤ A * ∏ j, P.pmf (y j))
    (hQ : ∀ y, (∏ j, V.pmf (y j)) ≤ F * Q.pmf y)
    (hH : (∑ y, P.pmf y * (P.pmf y / V.pmf y) ^ s) ≤ H) :
    ∃ G : (Fin M → Y) → ℝ, (∀ y, 0 ≤ G y ∧ G y ≤ Λ y) ∧
      (∀ y, G y ≤ T * Q.pmf y) ∧
      (∑ y, (Λ y - G y)) ≤ A * (A * F / T) ^ s * H ^ M := by
  classical
  let G : (Fin M → Y) → ℝ := fun y => if Λ y ≤ T * Q.pmf y then Λ y else 0
  let u (y : Fin M → Y) := ∏ j, P.pmf (y j)
  let v (y : Fin M → Y) := ∏ j, V.pmf (y j)
  have hu (y) : 0 ≤ u y := Finset.prod_nonneg fun i _ => P.nonneg _
  have hv (y) : 0 < v y := Finset.prod_pos fun i _ => hV _
  have hscale : 0 < A * F / T := by positivity
  refine ⟨G, ?_, ?_, ?_⟩
  · intro y
    dsimp only [G]
    split_ifs <;> simp [(hΛ y).1]
  · intro y
    dsimp only [G]
    split_ifs with hy
    · exact hy
    · exact mul_nonneg hT.le (Q.nonneg y)
  have htail (y : Fin M → Y) : Λ y - G y ≤
      (A * (A * F / T) ^ s) * (u y * (u y / v y) ^ s) := by
    by_cases hy : Λ y ≤ T * Q.pmf y
    · rw [show G y = Λ y from ite_eq_left hy, sub_self]
      exact mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hscale.le _))
        (mul_nonneg (hu y) (Real.rpow_nonneg (div_nonneg (hu y) (hv y).le) _))
    · have hbig : 1 ≤ (A * F / T) * (u y / v y) := by
        rw [div_mul_div_comm]
        apply (le_div_iff₀ (mul_pos hT (hv y))).2
        have h1 := mul_le_mul_of_nonneg_left (hQ y) hT.le
        have h2 := mul_lt_mul_of_pos_left (lt_of_not_ge hy) hF
        have h3 := mul_le_mul_of_nonneg_left (hΛ y).2 hF.le
        nlinarith
      have hp := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hbig hs
      rw [Real.one_rpow, Real.mul_rpow hscale.le (div_nonneg (hu y) (hv y).le)] at hp
      rw [show G y = 0 from ite_eq_right hy, sub_zero]
      calc
        Λ y ≤ A * u y := (hΛ y).2
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hp (mul_nonneg hA.le (hu y))
          convert h using 1 <;> ring
  have hmoment (y : Fin M → Y) : u y * (u y / v y) ^ s =
      ∏ j, (P.pmf (y j) * (P.pmf (y j) / V.pmf (y j)) ^ s) := by
    dsimp [u, v]
    let w (j : Fin M) := P.pmf (y j) / V.pmf (y j)
    have hw (j) : 0 ≤ w j := div_nonneg (P.nonneg _) (hV _).le
    have hp (S : Finset (Fin M)) : (∏ j ∈ S, w j) ^ s = ∏ j ∈ S, w j ^ s := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj,
          Real.mul_rpow (hw j) (Finset.prod_nonneg fun j _ => hw j), ih]
    rw [← Finset.prod_div_distrib, hp, Finset.prod_mul_distrib]
  calc
    _ ≤ ∑ y, (A * (A * F / T) ^ s) * (u y * (u y / v y) ^ s) :=
      Finset.sum_le_sum fun y _ => htail y
    _ = A * (A * F / T) ^ s * (∑ y, P.pmf y * (P.pmf y / V.pmf y) ^ s) ^ M := by
      simp_rw [hmoment]
      rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin M) y =>
        P.pmf y * (P.pmf y / V.pmf y) ^ s)]
      simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA.le (Real.rpow_nonneg hscale.le _))
      apply pow_le_pow_left₀ _ hH
      exact Finset.sum_nonneg fun y _ =>
        mul_nonneg (P.nonneg _) (Real.rpow_nonneg (div_nonneg (P.nonneg _) (hV _).le) _)

run_cmd do
  let decl := ``prefix_restriction_of_moment
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
