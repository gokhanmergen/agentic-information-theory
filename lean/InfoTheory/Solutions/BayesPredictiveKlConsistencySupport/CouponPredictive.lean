import InfoTheory.Solutions.BayesPredictiveKlConsistencySupport.Prior
import InfoTheory.Solutions.BayesPredictiveKlConsistencySupport.CouponEvent

open scoped BigOperators ENNReal

namespace InfoTheory.Solutions.BayesPredictiveKlConsistency

open InfoTheory.Problems.BayesPredictiveKlConsistency

section RelativeLikelihood

variable {ι : Type*} [Countable ι]

/-- The predictive can be calculated from ratios to any strictly positive
common likelihood, with raw prior weights. -/
theorem encodedPredictive_eq_of_relative (P : PMF ℕ) (raw : ι → ℝ≥0∞)
    (h0 : (∑' i, raw i) ≠ 0) (hfin : (∑' i, raw i) ≠ ⊤) (Q : ι → PMF ℕ)
    {n : ℕ} (xs : Fin n → ℕ) (r : ι → ℝ≥0∞) (x : ℕ)
    (hP : (∏ t, P (xs t)) ≠ 0) (hr : (∑' i, raw i * r i) ≠ 0)
    (hratio : ∀ i, (∏ t, Q i (xs t)) = r i * ∏ t, P (xs t)) :
    predictive (encodedPrior raw h0 hfin) (encodedModels Q P) xs x =
      (∑' i, raw i * r i * Q i x) / ∑' i, raw i * r i := by
  let T := ∏ t, P (xs t)
  have hT : T ≠ ⊤ := ENNReal.prod_ne_top (fun i _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (P.coe_le_one (xs i)))
  have hden : (∑' i, raw i * ∏ t, Q i (xs t)) = (∑' i, raw i * r i) * T := by
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun i => by rw [hratio, mul_assoc]
  have hnum : (∑' i, raw i * (∏ t, Q i (xs t)) * Q i x) =
      (∑' i, raw i * r i * Q i x) * T := by
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun i => by rw [hratio]; dsimp [T]; ac_rfl
  rw [encodedPredictive_apply raw h0 hfin Q P xs (by rw [hden]; exact mul_ne_zero hr hP),
    hnum, hden, ENNReal.mul_div_mul_right _ _ hP hT]

/-- A surviving component gives a lower bound on the denominator. Combined
with an upper bound on the relative numerator, it controls the predictive. -/
theorem encodedPredictive_le_of_relative_numerator (P : PMF ℕ) (raw : ι → ℝ≥0∞)
    (h0 : (∑' i, raw i) ≠ 0) (hfin : (∑' i, raw i) ≠ ⊤) (Q : ι → PMF ℕ)
    {n : ℕ} (xs : Fin n → ℕ) (r : ι → ℝ≥0∞) (x : ℕ)
    (hP : (∏ t, P (xs t)) ≠ 0)
    (hratio : ∀ i, (∏ t, Q i (xs t)) = r i * ∏ t, P (xs t))
    (winner : ι) (d : ℝ≥0∞) (hd : 0 < d) (hdFin : d ≠ ⊤)
    (hwinner : d ≤ raw winner * r winner) (s : ℝ≥0∞)
    (hnum : (∑' i, raw i * r i * Q i x) ≤ (s * P x) * d) :
    predictive (encodedPrior raw h0 hfin) (encodedModels Q P) xs x ≤ s * P x := by
  have hden : d ≤ ∑' i, raw i * r i := hwinner.trans <| by
    simpa only using (le_tsum (fun i => raw i * r i) winner)
  have hr : (∑' i, raw i * r i) ≠ 0 := (hd.trans_le hden).ne'
  rw [encodedPredictive_eq_of_relative P raw h0 hfin Q xs r x hP hr hratio]
  calc
    _ ≤ ((s * P x) * d) / d := by gcongr
    _ = s * P x := ENNReal.mul_div_cancel_right hd.ne' hdFin

end RelativeLikelihood


/-- On the one-missing-symbol history, fitted models through the current block
contribute zero at the missing symbol. Later fitted models contribute at most
their raw weights times the true mass. The contamination budget is separate. -/
theorem blockRelativeNumerator_le (P : PMF ℕ) (K : ℕ → ℕ)
    (hK : ∀ j, 0 < K j) (c g : ℕ → ℝ≥0∞)
    (G : ℕ → PMF ℕ) (F : ∀ j, Fin (K j) → PMF ℕ)
    (rG : ℕ → ℝ≥0∞) (rF : ∀ j, Fin (K j) → ℝ≥0∞)
    (stage x : ℕ)
    (hG : ∀ j, G j x ≤ P x)
    (hF : ∀ j i, rF j i * F j i x ≤ if stage < j then P x else 0) :
    (∑' i, blockRawWeight K c g i * (Sum.elim rG (Sigma.uncurry rF) i) *
        blockModels K G F i x) ≤
      ((∑' j, c j * rG j) + (∑' j, if stage < j then g j else 0)) * P x := by
  simp only [mul_assoc]
  rw [blockRawWeight_tsum_mul]
  simp only [Sum.elim_inl, Sum.elim_inr, Sigma.uncurry, blockModels_inl, blockModels_inr]
  rw [add_mul, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine add_le_add (tsum_le_tsum fun j => ?_) (tsum_le_tsum fun j => ?_)
  · rw [mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hG j))
  · by_cases hj : stage < j
    · have hK₀ : (K j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hK j).ne'
      simp only [ite_eq_left hj]
      calc
        _ ≤ (g j / (K j : ℝ≥0∞)) * ∑ _ : Fin (K j), P x :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => by simpa only [ite_eq_left hj] using hF j i)
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
          rw [← mul_assoc, ENNReal.div_mul_cancel hK₀ (ENNReal.natCast_ne_top _)]
    · have hz : ∀ i, rF j i * F j i x = 0 := fun i =>
        le_antisymm (by simpa [hj] using hF j i) zero_le
      simp [hj, hz]

end InfoTheory.Solutions.BayesPredictiveKlConsistency
