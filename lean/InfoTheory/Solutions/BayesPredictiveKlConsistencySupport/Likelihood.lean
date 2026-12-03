import InfoTheory.Solutions.BayesPredictiveKlConsistencySupport.Components

open scoped BigOperators ENNReal

namespace InfoTheory.Solutions.BayesPredictiveKlConsistency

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

/-- All contamination likelihood factors agree on samples omitting the marker. -/
theorem contaminated_prod_of_ne (P : PMF ℕ) {z n : ℕ} {a : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (xs : Fin n → ℕ) (hz : ∀ i, xs i ≠ z) :
    (∏ i, contaminated P z a ha₀ ha₁ (xs i)) =
      ENNReal.ofReal a ^ n * ∏ i, P (xs i) := by
  have h (i : Fin n) : contaminated P z a ha₀ ha₁ (xs i) = ENNReal.ofReal a * P (xs i) := by
    simp [contaminated_apply, PMF.pure_apply, hz i]
  simp_rw [h, Finset.prod_mul_distrib]
  simp

end InfoTheory.Solutions.BayesPredictiveKlConsistency
