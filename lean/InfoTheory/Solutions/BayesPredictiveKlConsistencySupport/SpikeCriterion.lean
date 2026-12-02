import InfoTheory.Known.Certificates.BayesPredictiveKlConsistency

open scoped BigOperators ENNReal

namespace InfoTheory.Solutions.BayesPredictiveKlConsistency

open InfoTheory.Problems.BayesPredictiveKlConsistency
open InfoTheory.Known.Certificates.BayesPredictiveKlConsistency

/-- A tail bound on the numerator transfers to the predictive-to-truth ratio.
Terms that assign zero mass to the tested symbol require no likelihood control. -/
theorem predictive_le_of_numerator_le {P w : PMF ℕ} {Q : ℕ → PMF ℕ}
    {n : ℕ} {xs : Fin n → ℕ} (hLik : mixLik w Q xs ≠ 0)
    (r : ℕ → ℝ≥0∞) (x : ℕ)
    (h : ∀ k, w k * (∏ i, Q k (xs i)) * Q k x ≤ r k * P x) :
    predictive w Q xs x ≤ ((∑' k, r k) / mixLik w Q xs) * P x := by
  rw [predictive_apply_of_ne hLik, div_eq_mul_inv, div_eq_mul_inv]
  have hsum := tsum_le_tsum h
  rw [ENNReal.tsum_mul_right] at hsum
  calc
    _ ≤ ((∑' k, r k) * P x) * (mixLik w Q xs)⁻¹ := mul_le_mul' hsum le_rfl
    _ = _ := by ac_rfl

private theorem le_phi_of_ratio {p q t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : q ≤ Real.exp (-t) * p) :
    (t - 1) * p ≤ phi p q := by
  have hExp := mul_le_mul_of_nonneg_left h (Real.exp_nonneg t)
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hExp
  have hlog : t ≤ Real.log (p / q) :=
    (Real.le_log_iff_exp_le (div_pos hp hq)).2 ((le_div_iff₀ hq).2 hExp)
  have hmul := mul_le_mul_of_nonneg_left hlog hp.le
  unfold phi
  nlinarith only [hmul, hq.le]

/-- A uniformly suppressed set of atoms contributes to KL in proportion to
its true mass. The estimate works directly with the nonnegative KL summands. -/
theorem klNat_ge_finset_of_suppression (P Q : PMF ℕ) (A : Finset ℕ)
    (t : ℝ) (ht : 1 ≤ t)
    (hs : ∀ x ∈ A, Q x ≤ ENNReal.ofReal (Real.exp (-t)) * P x) :
    ENNReal.ofReal (t - 1) * (∑ x ∈ A, P x) ≤ klNat P Q := by
  classical
  rw [klNat_eq_tsum, Finset.mul_sum]
  refine (Finset.sum_le_sum fun x hx => ?_).trans (sum_le_tsum A)
  by_cases hp : P x = 0
  · simp [hp]
  by_cases hq : Q x = 0
  · simp [hp, hq]
  simp only [ite_eq_right hp, ite_eq_right hq]
  have hpFin : P x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (P.coe_le_one x)
  have hqFin : Q x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (Q.coe_le_one x)
  have hpPos := ENNReal.toReal_pos hp hpFin
  have hqPos := ENNReal.toReal_pos hq hqFin
  have hReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpFin) (hs x hx)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hReal
  calc
    _ = ENNReal.ofReal ((t - 1) * (P x).toReal) := by
      rw [ENNReal.ofReal_mul (sub_nonneg.mpr ht), ENNReal.ofReal_toReal hpFin]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_phi_of_ratio hpPos hqPos hReal)

/-- A finite set of histories with a common conditional-loss lower bound
contributes its true probability times that bound to the frozen expected risk. -/
theorem event_mass_mul_le_bayesRisk (P w : PMF ℕ) (Q : ℕ → PMF ℕ)
    {n : ℕ} (E : Finset (Fin n → ℕ)) (c : ℝ≥0∞)
    (hE : ∀ xs ∈ E, c ≤ klNat P (predictive w Q xs)) :
    (∑ xs ∈ E, ∏ i, P (xs i)) * c ≤ bayesRisk P w Q n := by
  unfold bayesRisk
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum (fun xs hxs => mul_le_mul' le_rfl (hE xs hxs))).trans
    (sum_le_tsum E)

/-- Fixed positive spikes at unbounded sample sizes refute the frozen conclusion. -/
theorem not_tendsto_bayesRisk_of_spikes (P w : PMF ℕ) (Q : ℕ → PMF ℕ)
    {c : ℝ≥0∞} (hc : 0 < c)
    (h : ∀ N : ℕ, ∃ n ≥ N, c ≤ bayesRisk P w Q n) :
    ¬ Filter.Tendsto (bayesRisk P w Q) Filter.atTop (nhds 0) := by
  intro hlim
  have he : ∀ᶠ n in Filter.atTop, bayesRisk P w Q n < c :=
    hlim.eventually (Iio_mem_nhds hc)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 he
  obtain ⟨n, hn, hnc⟩ := h N
  exact (not_lt_of_ge hnc) (hN n hn)

end InfoTheory.Solutions.BayesPredictiveKlConsistency
