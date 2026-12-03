import InfoTheory.Solutions.BayesPredictiveKlConsistencySupport.CouponPredictive
import InfoTheory.Solutions.BayesPredictiveKlConsistencySupport.Likelihood

open scoped BigOperators ENNReal

namespace InfoTheory.Solutions.BayesPredictiveKlConsistency

open InfoTheory.Problems.BayesPredictiveKlConsistency

/-- One fitted model preserves the prefix except for the selected missing atom. -/
noncomputable def omittedSymbolModels (P : PMF ℕ) (z : ℕ) {K : ℕ → ℕ}
    (D : ℕ → Finset ℕ) (atom : ∀ j, Fin (K j) ↪ ℕ) (j : ℕ) (i : Fin (K j)) :
    PMF ℕ :=
  retainOn P ((D j).erase (atom j i)) z

/-- The model that removes the unseen symbol is the only surviving fitted
model in the current block. Earlier model likelihoods vanish, and the
combined weight budget controls the prediction on the unseen symbol. -/
theorem coupon_history_suppression (P : PMF ℕ) (z : ℕ) (hz : P z = 0)
    (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j)
    (D : ℕ → Finset ℕ) (atom : ∀ j, Fin (K j) ↪ ℕ)
    (hmem : ∀ j i, atom j i ∈ D j)
    (hnew : ∀ j k, j < k → ∀ i, atom k i ∉ D j)
    (hP : ∀ j x, x ∈ D j → P x ≠ 0)
    (c g : ℕ → ℝ≥0∞) (hc : c 0 ≠ 0)
    (hfin : (∑' i, blockRawWeight K c g i) ≠ ⊤)
    (retained : ℕ → ℝ) (hret₀ : ∀ j, 0 ≤ retained j) (hret₁ : ∀ j, retained j ≤ 1)
    (stage : ℕ) (hg : g stage ≠ 0) (hgFin : g stage ≠ ⊤)
    (n : ℕ) (q : ℝ≥0∞)
    (hbudget : (∑' j, c j * ENNReal.ofReal (retained j)^n)
      + (∑' j, if stage < j then g j else 0) ≤ q * (g stage / K stage))
    (a : ℕ) (ha : a ∈ Finset.univ.map (atom stage))
    (xs : Fin n → ℕ) (hxs : xs ∈
      uniqueMissing n (Finset.univ.map (atom stage)) a ∩ historyIn n (D stage)) :
    predictive
      (encodedPrior (blockRawWeight K c g) (blockRawWeight_tsum_ne_zero K c g hc) hfin)
      (encodedModels (blockModels K (fun j => contaminated P z (retained j)
        (hret₀ j) (hret₁ j)) (omittedSymbolModels P z D atom)) P) xs a ≤ q * P a := by
  classical
  let G := fun j => contaminated P z (retained j) (hret₀ j) (hret₁ j)
  let F := omittedSymbolModels P z D atom
  let rG := fun j => ENNReal.ofReal (retained j)^n
  let rF := fun j (i : Fin (K j)) =>
    if ∀ t, xs t ∈ (D j).erase (atom j i) then (1 : ℝ≥0∞) else 0
  let r : BlockComponent K → ℝ≥0∞ := Sum.elim rG (Sigma.uncurry rF)
  have hKpos (j : ℕ) : 0 < K j := (by decide : 0 < 2).trans_le (hK j)
  have hxsD (i : Fin n) : xs i ∈ D stage := hxs.2 i (Set.mem_univ i)
  have hxsP (i : Fin n) : P (xs i) ≠ 0 := hP stage _ (hxsD i)
  have hxsZ (i : Fin n) : xs i ≠ z := by
    intro h
    exact hxsP i (by rw [h, hz])
  obtain ⟨winner, -, hwin⟩ := Finset.mem_map.mp ha
  have haD : a ∈ D stage := hwin ▸ hmem stage winner
  have haZ : a ≠ z := by
    intro h
    exact hP stage a haD (by rw [h, hz])
  obtain ⟨havoid, hseen⟩ := mem_uniqueMissing_iff.mp hxs.1
  have hcard : 1 < (Finset.univ.map (atom stage)).card := by
    simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using (by decide : 1 < 2).trans_le (hK stage)
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne hcard a
  obtain ⟨iHit, hiHit⟩ := hseen b hb hba
  obtain ⟨bIndex, -, hbIndex⟩ := Finset.mem_map.mp hb
  have hratio : ∀ i : BlockComponent K,
      (∏ t, blockModels K G F i (xs t)) = r i * ∏ t, P (xs t) := by
    intro i
    rcases i with j | ⟨j, k⟩
    · exact contaminated_prod_of_ne P (hret₀ j) (hret₁ j) xs hxsZ
    · change (∏ t, retainOn P ((D j).erase (atom j k)) z (xs t)) = rF j k * ∏ t, P (xs t)
      by_cases hm : ∀ t, xs t ∈ (D j).erase (atom j k)
      · simpa only [rF, ite_eq_left hm, one_mul] using
          retainOn_prod_of_mem P ((D j).erase (atom j k)) xs hxsZ hm
      · obtain ⟨i, hi⟩ := not_forall.mp hm
        simpa only [rF, ite_eq_right hm, zero_mul] using
          retainOn_prod_of_exists_notMem P ((D j).erase (atom j k)) xs ⟨i, hxsZ i, hi⟩
  have hG (j : ℕ) : G j a ≤ P a := by
    simp only [G, contaminated_apply, PMF.pure_apply, haZ,
      ite_false, mul_zero, add_zero]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (hret₁ j))
  have hF (j : ℕ) (i : Fin (K j)) : rF j i * F j i a ≤ if stage < j then P a else 0 := by
    by_cases hj : stage < j
    · rw [ite_eq_left hj]
      have hval : F j i a ≤ P a := by
        change retainOn P ((D j).erase (atom j i)) z a ≤ P a
        rw [retainOn_apply_of_ne P _ haZ]
        split_ifs <;> simp
      have hr1 : rF j i ≤ 1 := by
        dsimp only [rF]
        split_ifs <;> simp
      exact (mul_le_mul' hr1 hval).trans_eq (one_mul _)
    · rw [ite_eq_right hj]
      obtain hj' | hj' := (le_of_not_gt hj).lt_or_eq
      · have hone : ¬ ∀ t, xs t ∈ (D j).erase (atom j i) := by
          intro hh
          exact hnew j stage hj' bIndex (by
            simpa only [hbIndex, ← hiHit] using Finset.mem_of_mem_erase (hh iHit))
        simp only [rF, ite_eq_right hone, zero_mul, le_refl]
      · subst j
        by_cases hi : i = winner
        · subst i
          have hval : F stage winner a = 0 := by
            simp [F, omittedSymbolModels, retainOn_apply_of_ne P _ haZ, hwin]
          simp [hval]
        · have hne : atom stage i ≠ a := by
            rw [← hwin]
            exact fun he => hi ((atom stage).injective he)
          obtain ⟨t, ht⟩ := hseen (atom stage i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩) hne
          have hm : ¬ ∀ t, xs t ∈ (D stage).erase (atom stage i) := fun h =>
            (Finset.mem_erase.mp (h t)).1 ht
          simp only [rF, ite_eq_right hm, zero_mul, le_refl]
  have hrWin : rF stage winner = 1 := by
    simp only [rF, ite_eq_left (show ∀ i, xs i ∈ (D stage).erase (atom stage winner) from
      fun i => Finset.mem_erase.mpr ⟨hwin.symm ▸ havoid i, hxsD i⟩)]
  have hdivPos : 0 < g stage / (K stage : ℝ≥0∞) := by
    exact ENNReal.div_pos hg (ENNReal.natCast_ne_top _)
  have hdivFin : g stage / (K stage : ℝ≥0∞) ≠ ⊤ := by
    exact ENNReal.div_ne_top hgFin (by exact_mod_cast (hKpos stage).ne')
  apply encodedPredictive_le_of_relative_numerator P (blockRawWeight K c g) _ _
    (blockModels K G F) xs r a (Finset.prod_ne_zero_iff.mpr fun i _ => hxsP i)
    hratio (.inr ⟨stage, winner⟩) _ hdivPos hdivFin
  · change g stage / (K stage : ℝ≥0∞) ≤ g stage / (K stage : ℝ≥0∞) * rF stage winner
    rw [hrWin, mul_one]
  · refine (blockRelativeNumerator_le P K hKpos c g G F rG rF stage a hG hF).trans ?_
    exact (mul_le_mul' hbudget le_rfl).trans_eq (by ac_rfl)

end InfoTheory.Solutions.BayesPredictiveKlConsistency
