module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.GoodHistory

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Histories that stop in the initial run are retained only when their
common probability exceeds the cutoff. -/
noncomputable def retainedStopHistories (μ : Measure Ω) (stop : Set Ω) (η : ℝ) :
    Set Ω := if η < μ.real stop then stop else ∅

theorem measurableSet_retainedStopHistories (μ : Measure Ω) {stop : Set Ω} (η : ℝ)
    (hs : MeasurableSet stop) : MeasurableSet (retainedStopHistories μ stop η) := by
  unfold retainedStopHistories
  split <;> simp_all

theorem retainedStopHistories_subset (μ : Measure Ω) (stop : Set Ω) (η : ℝ) :
    retainedStopHistories μ stop η ⊆ stop := by
  unfold retainedStopHistories
  split <;> simp_all

/-- The retained stopping histories and good switching histories
together have the probability used in the capped induction. -/
theorem bellman_retained_mass (μ : Measure Ω) [IsProbabilityMeasure μ]
    {stop switching good : Set Ω} (hpartition : stop ∪ switching = univ)
    (hg : good ⊆ switching) {M η q : ℝ} (hM : 1 ≤ M) (hη : 0 ≤ η)
    (hbad : μ.real (switching \ good) ≤ η + M^2*η + q) :
    1 - 4*M^2*η - q ≤ μ.real (retainedStopHistories μ stop η ∪ good) := by
  let retained := retainedStopHistories μ stop η
  have hret : retained ⊆ stop := retainedStopHistories_subset μ stop η
  have hsmall : μ.real (stop \ retained) ≤ η := by
    dsimp only [retained, retainedStopHistories]
    split
    · simpa only [sdiff_self, measureReal_empty] using hη
    · simpa only [sdiff_empty] using le_of_not_gt ‹¬η < μ.real stop›
  have hcover : ((retained ∪ good) ∪ (stop \ retained)) ∪ (switching \ good) = univ := by
    calc
      _ = ((stop \ retained) ∪ retained) ∪ ((switching \ good) ∪ good) := by
        ext ω
        simp only [mem_union]
        tauto
      _ = univ := by rw [sdiff_union_of_subset hret, sdiff_union_of_subset hg, hpartition]
  have h₁ := measureReal_union_le (μ := μ) (retained ∪ good) (stop \ retained)
  have h₂ := measureReal_union_le (μ := μ) ((retained ∪ good) ∪ (stop \ retained))
    (switching \ good)
  rw [hcover] at h₂
  have hone : μ.real univ = 1 := by simp [measureReal_def]
  rw [hone] at h₂
  have hM₂ : 1 ≤ M^2 := by nlinarith only [hM, sq_nonneg (M-1)]
  have hmul := mul_nonneg (sub_nonneg.mpr hM₂) hη
  change _ ≤ μ.real (retained ∪ good)
  nlinarith only [h₁, h₂, hsmall, hbad, hmul, hη]

/-- The positive-part threshold after a step and then the remaining
induction equals the single residual threshold with the full margin. -/
theorem bellman_residual_threshold {g drift δ : ℝ} {r : ℕ} (hδ : 0 ≤ δ) :
    max (max (g - drift - 2*δ) 0 - 2*(r:ℝ)*δ) 0 =
      max (g - 2*((r:ℝ)+1)*δ - drift) 0 := by
  have hr : 0 ≤ 2*(r:ℝ)*δ := by positivity
  by_cases h : 0 ≤ g - drift - 2*δ
  · rw [max_eq_left h]
    congr 1
    ring
  · rw [max_eq_right (le_of_not_ge h), max_eq_right (by linarith only [hr])]
    exact (max_eq_right (by linarith only [le_of_not_ge h,hr])).symm

/-- Convert the induction estimates for the subclasses reached after a
switch into a pointwise bound on the entire history cost. -/
theorem bellman_switch_history_lower {Q : Type*} [Fintype Q]
    (value remaining : Q → ℝ) {F cost ρ ξ M : ℝ}
    (hM : (Fintype.card Q : ℝ) ≤ M) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hξ : 0 ≤ ξ) (hcost : 0 ≤ cost)
    (hchild : ∀ q, (1-ρ)*value q - ξ ≤ remaining q)
    (hF : F ≤ cost + ∑ q, value q) :
    (1-ρ)*F - M*ξ ≤ cost + ∑ q, remaining q := by
  have hm := mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr hρ₁)
  have hc := mul_nonneg hρ₀ hcost
  have hsum := Finset.sum_le_sum fun q (_ : q ∈ (Finset.univ : Finset Q)) => hchild q
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith only [hm, hc, hsum, mul_le_mul_of_nonneg_right hM hξ]

/-- Integrate the stop and switch branch lower bounds, discarding bad
histories at the capped cost. The stop loss is zero once the terminal
large-scale conditions are met. -/
theorem bellman_integrate_step (μ : Measure Ω) [IsProbabilityMeasure μ]
    {stop switching good : Set Ω} (hgood : MeasurableSet good)
    (hdisj : Disjoint stop switching) (hpartition : stop ∪ switching = univ)
    (hg : good ⊆ switching) (cost : Ω → ℝ) (hc : Integrable cost μ) (hc₀ : 0 ≤ᵐ[μ] cost)
    {M η q F cap ξ stopLoss : ℝ} {r : ℕ}
    (hM : 1 ≤ M) (hη : 0 ≤ η) (hq : 0 ≤ q)
    (hρ : 4*M^2*(r:ℝ)*η ≤ 1) (hF₀ : 0 ≤ F) (hF : F ≤ cap)
    (hξ : 0 ≤ ξ) (hbad : μ.real (switching \ good) ≤ η + M^2*η + q)
    (ht : μ.real (retainedStopHistories μ stop η) * F - stopLoss ≤
      ∫ ω in retainedStopHistories μ stop η, cost ω ∂μ)
    (hsw : ∀ᵐ ω ∂μ.restrict good, (1-4*M^2*(r:ℝ)*η)*F - M*ξ ≤ cost ω) :
    (1 - 4*M^2*((r:ℝ)+1)*η)*F - (M*ξ + q*cap + stopLoss) ≤ ∫ ω, cost ω ∂μ := by
  let retained := retainedStopHistories μ stop η
  let ρ := 4*M^2*(r:ℝ)*η
  let θ := 4*M^2*η
  let K := (1-ρ)*F
  have hρ₀ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hK₀ : 0 ≤ K := mul_nonneg (sub_nonneg.mpr hρ) hF₀
  have hKF : K ≤ F := by dsimp [K]; nlinarith only [mul_nonneg hρ₀ hF₀]
  have hret : retained ⊆ stop := retainedStopHistories_subset μ stop η
  have hd := hdisj.mono hret hg
  have hsum := bellman_retained_mass μ hpartition hg hM hη hbad
  have hswI : μ.real good * (K - M*ξ) ≤ ∫ ω in good, cost ω ∂μ := by
    have hl := integral_mono_ae (integrable_const (K-M*ξ)) hc.integrableOn hsw
    simpa only [setIntegral_const, smul_eq_mul] using hl
  have hcov : μ.real good ≤ 1 := by
    simpa [measureReal_def] using
      (measureReal_mono (μ := μ) (subset_univ good))
  have hpad := mul_le_mul_of_nonneg_right hcov (mul_nonneg (zero_le_one.trans hM) hξ)
  have hstop' : μ.real retained * K - stopLoss ≤ ∫ ω in retained, cost ω ∂μ := by
    linarith only [ht, mul_le_mul_of_nonneg_left hKF (measureReal_nonneg (μ := μ) (s := retained))]
  have hInt := setIntegral_le_integral (s := retained ∪ good) hc hc₀
  rw [setIntegral_union hd hgood hc.integrableOn hc.integrableOn] at hInt
  have hmass : (1-θ-q) * K ≤ (μ.real retained + μ.real good)*K := by
    apply mul_le_mul_of_nonneg_right _ hK₀
    rwa [← measureReal_union hd hgood]
  have hfactor : (1-ρ-θ)*F - q*cap ≤ (1-θ-q)*K := by
    dsimp only [K]
    have hcross := mul_nonneg (mul_nonneg hθ hρ₀) hF₀
    have hq' := mul_le_mul_of_nonneg_left (hKF.trans hF) hq
    calc
      _ ≤ (1-ρ-θ)*F - q*((1-ρ)*F) := by linarith only [hq']
      _ ≤ _ := by nlinarith only [hcross]
  have hrate : 4*M^2*((r:ℝ)+1)*η = ρ+θ := by dsimp [ρ, θ]; ring
  rw [hrate]
  nlinarith only [hfactor, hmass, hInt, hstop', hswI, hpad]

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
