import InfoTheory.Solutions.BayesPredictiveKlConsistencySupport.Components
import InfoTheory.Solutions.BayesPredictiveKlConsistencySupport.SpikeCriterion

open scoped BigOperators ENNReal

namespace InfoTheory.Solutions.BayesPredictiveKlConsistency

open InfoTheory.Problems.BayesPredictiveKlConsistency

/-- Preserve the masses on a finite set, sending every other letter to a marker. -/
noncomputable def retainOn (P : PMF ℕ) (D : Finset ℕ) (z : ℕ) : PMF ℕ :=
  P.map (fun x => if x ∈ D then x else z)

theorem retainOn_apply_of_ne (P : PMF ℕ) (D : Finset ℕ) {z x : ℕ} (hx : x ≠ z) :
    retainOn P D z x = if x ∈ D then P x else 0 := by
  rw [retainOn, PMF.map_apply]
  rw [tsum_eq_single x]
  · by_cases h : x ∈ D <;> simp [h, hx]
  · intro y hy
    by_cases h : y ∈ D <;> simp [h, hx, Ne.symm hy]

theorem retainOn_prod_of_mem (P : PMF ℕ) (D : Finset ℕ) {z n : ℕ}
    (xs : Fin n → ℕ) (hz : ∀ i, xs i ≠ z) (hD : ∀ i, xs i ∈ D) :
    (∏ i, retainOn P D z (xs i)) = ∏ i, P (xs i) := by
  exact Finset.prod_congr rfl fun i _ => by rw [retainOn_apply_of_ne P D (hz i), ite_eq_left (hD i)]

theorem retainOn_prod_of_exists_notMem (P : PMF ℕ) (D : Finset ℕ) {z n : ℕ}
    (xs : Fin n → ℕ) (h : ∃ i, xs i ≠ z ∧ xs i ∉ D) :
    (∏ i, retainOn P D z (xs i)) = 0 := by
  obtain ⟨i, hi, hiD⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [retainOn_apply_of_ne P D hi, ite_eq_right hiD])

theorem retainOn_erase_prod_of_avoids (P : PMF ℕ) (D : Finset ℕ) {z a n : ℕ}
    (xs : Fin n → ℕ) (hz : ∀ i, xs i ≠ z) (hD : ∀ i, xs i ∈ D)
    (ha : ∀ i, xs i ≠ a) :
    (∏ i, retainOn P (D.erase a) z (xs i)) = ∏ i, P (xs i) :=
  retainOn_prod_of_mem P (D.erase a) xs hz fun i => Finset.mem_erase.mpr ⟨ha i, hD i⟩

theorem retainOn_erase_prod_of_hit (P : PMF ℕ) (D : Finset ℕ) {z a n : ℕ}
    (xs : Fin n → ℕ) (ha : a ≠ z) (h : ∃ i, xs i = a) :
    (∏ i, retainOn P (D.erase a) z (xs i)) = 0 := by
  obtain ⟨i, hi⟩ := h
  exact retainOn_prod_of_exists_notMem P (D.erase a) xs ⟨i, by simpa [hi] using ha, by simp [hi]⟩

/-- All contamination likelihood factors agree on samples omitting the marker. -/
theorem contaminated_prod_of_ne (P : PMF ℕ) {z n : ℕ} {a : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (xs : Fin n → ℕ) (hz : ∀ i, xs i ≠ z) :
    (∏ i, contaminated P z a ha₀ ha₁ (xs i)) =
      ENNReal.ofReal a ^ n * ∏ i, P (xs i) := by
  have h (i : Fin n) : contaminated P z a ha₀ ha₁ (xs i) = ENNReal.ofReal a * P (xs i) := by
    simp [contaminated_apply, PMF.pure_apply, hz i]
  simp_rw [h, Finset.prod_mul_distrib]
  simp

/-- Cancel the true sample likelihood. A component agreeing with the truth
on the sample supplies the denominator, and $r$ bounds the numerator after
factoring out the truth's sample and test-letter likelihoods. -/
theorem predictive_le_of_relative_numerator {P w : PMF ℕ} {Q : ℕ → PMF ℕ}
    {n : ℕ} {xs : Fin n → ℕ} {j x : ℕ} {s : ℝ≥0∞} (r : ℕ → ℝ≥0∞)
    (hw : w j ≠ 0) (hp : ∀ i, P (xs i) ≠ 0)
    (hJ : (∏ i, Q j (xs i)) = ∏ i, P (xs i))
    (hr : (∑' k, r k) ≤ s * w j)
    (h : ∀ k, w k * (∏ i, Q k (xs i)) * Q k x ≤
      r k * (∏ i, P (xs i)) * P x) :
    predictive w Q xs x ≤ s * P x := by
  let u : ℝ≥0∞ := ∏ i, P (xs i)
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  have hden : w j * u ≤ mixLik w Q xs := by
    change w j * (∏ i, P (xs i)) ≤ ∑' k, w k * ∏ i, Q k (xs i)
    rw [← hJ]
    exact le_tsum (fun k => w k * ∏ i, Q k (xs i)) j
  have hmix : mixLik w Q xs ≠ 0 :=
    ne_of_gt ((pos_iff_ne_zero.mpr (mul_ne_zero hw hu)).trans_le hden)
  have hnum := predictive_le_of_numerator_le hmix (fun k => r k * u) x h
  rw [ENNReal.tsum_mul_right] at hnum
  refine hnum.trans (mul_le_mul' ?_ le_rfl)
  calc
    ((∑' k, r k) * u) / mixLik w Q xs ≤ (s * w j * u) / mixLik w Q xs :=
      by simpa only [div_eq_mul_inv] using
        mul_le_mul' (mul_le_mul' hr (le_refl u)) (le_refl (mixLik w Q xs)⁻¹)
    _ ≤ (s * mixLik w Q xs) / mixLik w Q xs := by
      have hmul : s * w j * u ≤ s * mixLik w Q xs := by
        simpa only [mul_assoc] using mul_le_mul' (le_refl s) hden
      simp only [div_eq_mul_inv]
      exact mul_le_mul' hmul le_rfl
    _ = s := by
      rw [div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hmix (mixLik_ne_top w Q xs), mul_one]

end InfoTheory.Solutions.BayesPredictiveKlConsistency
