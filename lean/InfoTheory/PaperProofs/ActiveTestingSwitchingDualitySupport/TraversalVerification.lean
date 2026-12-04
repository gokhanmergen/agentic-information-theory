module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.OperationalRestart

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace Y] [MeasurableSpace A] [Countable A]

/-- A terminal event satisfying a pairwise likelihood threshold has
the manuscript's exponential false-report bound. This allows the
traversal's leaf and finite stopping time to depend on the history. -/
theorem stopped_verification_error_le (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a)
    {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : tr.HasCausalLaw μ policy P) (hν : tr.HasCausalLaw ν policy Q)
    (τ : Ω → ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | τ ω = n}))
    (threshold : ℝ)
    (hScore : ∀ ω ∈ E, threshold ≤ policy.logLikelihood P Q (τ ω) (tr.atTime (τ ω) ω)) :
    ν E ≤ ENNReal.ofReal (Real.exp (-threshold)) := by
  rw [tr.stopped_causal_likelihood policy P Q hPQ hQP hμ hν τ E hE]
  have hEm : MeasurableSet E := by
    have hEq : E = ⋃ n, E ∩ {ω | τ ω = n} := by ext ω; simp
    rw [hEq]
    exact MeasurableSet.iUnion fun n => tr.historySigma_le n _ (hE n)
  calc
    _ ≤ ∫⁻ _ in E, ENNReal.ofReal (Real.exp (-threshold)) ∂μ :=
      lintegral_mono_ae (ae_restrict_of_forall_mem hEm fun ω hω =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (hScore ω hω))))
    _ = ENNReal.ofReal (Real.exp (-threshold)) * μ E := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := mul_le_of_le_one_right' ((measure_mono (Set.subset_univ E)).trans_eq measure_univ)

/-- Conditional on a fixed batch entry history, the fresh likelihood
test has the same exponential guarantee for a batch of any length. -/
theorem restartKernel_fresh_verification_error_le (policy : CausalPolicy R Y A)
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a)
    (n k : ℕ) (x : CausalHistory R Y n) (threshold : ℝ) :
    policy.restartKernel Q n k x
      {y | threshold ≤ (policy.restartAt n x).logLikelihood P Q k
          ((CausalHistory.extendEquiv n k).symm y)} ≤ ENNReal.ofReal (Real.exp (-threshold)) := by
  let tail := policy.restartAt n x
  let t := restartTrace (R := R) (Y := Y) n
  let μ := policy.trajectoryRestart P n x
  let ν := policy.trajectoryRestart Q n x
  let E : Set (CausalHistory (CausalHistory R Y n) Y k) :=
    {y | threshold ≤ tail.logLikelihood P Q k y}
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (tail.measurable_logLikelihood P Q k)
  have hLawP : t.HasCausalLaw μ tail P := policy.restartAt_hasCausalLaw P n x
  have hLawQ : t.HasCausalLaw ν tail Q := policy.restartAt_hasCausalLaw Q n x
  have hMap := policy.trajectoryRestart_map_restartTrace Q n k x
  have hPull : ν ((t.atTime k) ⁻¹' E) =
      policy.restartKernel Q n k x ((CausalHistory.extendEquiv n k).symm ⁻¹' E) := by
    rw [← Measure.map_apply (t.measurable_atTime k) hE]
    change ((policy.trajectoryRestart Q n x).map ((restartTrace n).atTime k)) E = _
    rw [hMap, Measure.map_apply (CausalHistory.extendEquiv n k).symm.measurable hE]
  change policy.restartKernel Q n k x ((CausalHistory.extendEquiv n k).symm ⁻¹' E) ≤ _
  rw [← hPull]
  exact t.stopped_verification_error_le tail P Q hPQ hQP hLawP hLawQ (fun _ => k)
    ((t.atTime k) ⁻¹' E) (fun j => by
      by_cases hj : k = j
      · subst j
        simpa only [Set.ofPred_true, Set.inter_univ] using (comap_measurable (t.atTime k) hE)
      · simp [hj])
    threshold (fun _ hy => hy)

/-- The deterministic threshold allocation in the paper fits within
the target pairwise error budget. The finite partial sum on the right
telescopes after bounding the inverse squares. -/
theorem fallback_threshold_partial_sum_le (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 : ℝ)/((k:ℝ)+2)^2) ≤ 1 - 1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    let z : ℝ := (n:ℝ)+1
    have hz : 1 ≤ z := by dsimp [z]; linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hz₀ : 0 < z := zero_lt_one.trans_le hz
    have hg : (1:ℝ)/(z+1)^2 ≤ 1/z - 1/(z+1) := by
      calc
        _ ≤ 1/(z*(z+1)) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith only [hz]
        _ = _ := by field_simp; ring
    rw [show (n:ℝ)+2 = z+1 by dsimp [z]; ring]
    change (∑ k ∈ Finset.range n, (1:ℝ)/((k:ℝ)+2)^2) + 1/(z+1)^2 ≤
      1 - 1/(z+1)
    change (∑ k ∈ Finset.range n, (1:ℝ)/((k:ℝ)+2)^2) ≤ 1 - 1/z at ih
    linarith only [hg,ih]


theorem fallback_threshold_sum_le :
    (∑' k : ℕ, ENNReal.ofReal (1/((k:ℝ)+2)^2)) ≤ 1 := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  have h := fallback_threshold_partial_sum_le n
  exact (ENNReal.ofReal_le_ofReal (h.trans (sub_le_self _ (by positivity)))).trans_eq ENNReal.ofReal_one

/-- An arbitrary number of fallback attempts can be combined with
the leaf verification without exceeding twice the per-label leaf
budget. The labels index only false reports under the true law. -/
theorem traversal_verification_union_le {I : Type*} [Fintype I]
    (μ : Measure Ω) (leaf : I → Set Ω) (batch : ℕ → I → Set Ω) (b : ℝ≥0∞)
    (hLeaf : ∀ i, μ (leaf i) ≤ b)
    (hBatch : ∀ k i, μ (batch k i) ≤ b * ENNReal.ofReal (1/((k:ℝ)+2)^2)) :
    μ ((⋃ i, leaf i) ∪ ⋃ k, ⋃ i, batch k i) ≤ 2 * Fintype.card I * b := by
  classical
  have hL : μ (⋃ i, leaf i) ≤ (Fintype.card I : ℝ≥0∞)*b := by
    refine (measure_iUnion_le leaf).trans ?_
    rw [tsum_fintype]
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset I)) => hLeaf i)
  have hR (k : ℕ) : μ (⋃ i, batch k i) ≤
      ((Fintype.card I : ℝ≥0∞)*b) * ENNReal.ofReal (1/((k:ℝ)+2)^2) := by
    refine (measure_iUnion_le (batch k)).trans ?_
    rw [tsum_fintype, mul_assoc]
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset I)) => hBatch k i)
  have hSum : μ (⋃ k, ⋃ i, batch k i) ≤ (Fintype.card I : ℝ≥0∞)*b := by
    refine (measure_iUnion_le (fun k => ⋃ i, batch k i)).trans
      ((tsum_le_tsum hR).trans ?_)
    rw [ENNReal.tsum_mul_left]
    exact mul_le_of_le_one_right' fallback_threshold_sum_le
  exact (measure_union_le _ _).trans ((add_le_add hL hSum).trans_eq (by rw [← two_mul, mul_assoc]))

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
