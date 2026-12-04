module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedMean
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConstantActionEpoch

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {A : Type*} {R Y : Type u} [MeasurableSpace A] [Countable A]
  [MeasurableSpace R] [MeasurableSpace Y]

/-- Exponential moment at the fixed half-likelihood exponent, for a
single sample. This is the Hellinger affinity of the two observation laws. -/
def halfAffinity (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q] (a : A) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (Real.exp (-actionLogRatio P Q a y/2)) ∂P a

/-- The half-likelihood exponent gives a strict probability contraction
at any distinguishing action. Only mutual absolute continuity is used. -/
theorem halfAffinity_le_one (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (a : A) (hPQ : P a ≪ Q a) (hQP : Q a ≪ P a) :
    halfAffinity P Q a ≤ 1 ∧ (halfAffinity P Q a = 1 → P a = Q a) := by
  let L := actionLogRatio P Q a
  let f y := Real.exp (-L y)
  let g y := Real.exp (-L y/2)
  have hL : Measurable L :=
    (measurable_actionLogRatio P Q).comp (measurable_const.prodMk measurable_id)
  have hf : Measurable f := hL.neg.exp
  have hg : Measurable g := (hL.neg.div_const 2).exp
  have hf₀ (y : Y) : 0 ≤ f y := (Real.exp_pos _).le
  have hg₀ (y : Y) : 0 ≤ g y := (Real.exp_pos _).le
  have hSquare y : (g y)^2 = f y := by
    unfold g f
    rw [pow_two, ← Real.exp_add, add_halves]
  have hDensity : (P a).withDensity (fun y => ENNReal.ofReal (f y)) = Q a := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ hQP]
    apply withDensity_congr_ae
    filter_upwards [actionLogRatio_eq_llr P Q a hPQ,
      exp_neg_llr hPQ, Measure.rnDeriv_ne_top (Q a) (P a)] with y h₁ h₂ h₃
    change ENNReal.ofReal (Real.exp (-L y)) = _
    change L y = llr (P a) (Q a) y at h₁
    rw [h₁,h₂,ENNReal.ofReal_toReal h₃]
  have hMass : (∫⁻ y, ENNReal.ofReal (f y) ∂P a) = 1 := by
    have h := congrArg (fun ν : Measure Y => ν Set.univ) hDensity
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at h
    exact h
  have hFi : Integrable f (P a) := by
    refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ hf₀)).mpr ?_⟩
    rw [hMass]
    exact ENNReal.one_lt_top
  have hMeanF : (∫ y, f y ∂P a) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₀) hf.aestronglyMeasurable,
      hMass, ENNReal.toReal_one]
  let avg y := (1+f y)/2
  have hAvg : Integrable avg (P a) := ((integrable_const _).add hFi).div_const _
  have hAvgMean : (∫ y, avg y ∂P a) = 1 := by
    change (∫ y, (1+f y)/2 ∂P a) = 1
    rw [integral_div, integral_add (integrable_const _) hFi, hMeanF]
    simp
  have hgle y : g y ≤ avg y := by
    dsimp only [avg]
    nlinarith only [hSquare y, sq_nonneg (g y-1)]
  have hGi : Integrable g (P a) := hAvg.mono' hg.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hg₀ y)]; exact hgle y)
  have hgMean : (∫ y, g y ∂P a) ≤ 1 :=
    (integral_mono hGi hAvg hgle).trans_eq hAvgMean
  have hE : halfAffinity P Q a = ENNReal.ofReal (∫ y, g y ∂P a) :=
    (ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hg₀)).symm
  refine ⟨hE.trans_le ((ENNReal.ofReal_le_ofReal hgMean).trans_eq ENNReal.ofReal_one), ?_⟩
  intro hEqual
  have hGM : (∫ y, g y ∂P a) = 1 := by
    rw [hE] at hEqual
    have hR := congrArg ENNReal.toReal hEqual
    rwa [ENNReal.toReal_ofReal (integral_nonneg hg₀), ENNReal.toReal_one] at hR
  have hGap : (∫ y, avg y - g y ∂P a) = 0 := by
    rw [integral_sub hAvg hGi, hAvgMean, hGM, sub_self]
  have hAe := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun y => sub_nonneg.mpr (hgle y)) (hAvg.sub hGi)).mp hGap
  have hOne : (fun y => ENNReal.ofReal (f y)) =ᵐ[P a] fun _ => 1 := by
    filter_upwards [hAe] with y hy
    change avg y - g y = 0 at hy
    have hs : (g y-1)^2 = 0 := by
      dsimp only [avg] at hy
      nlinarith only [hy,hSquare y]
    have hg1 : g y = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
    rw [← hSquare y, hg1, one_pow, ENNReal.ofReal_one]
  rw [← hDensity, withDensity_congr_ae hOne]
  change P a = (P a).withDensity 1
  rw [withDensity_one]

/-- For a deterministic probe schedule, multiply the half-likelihood
moments of the sampled actions. -/
theorem historyLaw_halfAffinity (policy : CausalPolicy R Y A)
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (act : ℕ → A) (hact : ∀ n x, policy.next n x = act n) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q n x/2))
        ∂policy.historyLaw P n) = ∏ k ∈ Finset.range n, halfAffinity P Q (act k) := by
  induction n with
  | zero =>
    have : IsProbabilityMeasure policy.seed := policy.seed_probability
    simp only [historyLaw, logLikelihood, neg_zero, zero_div, Real.exp_zero,
      ENNReal.ofReal_one, Finset.range_zero, Finset.prod_empty]
    change (∫⁻ _ : R, (1:ℝ≥0∞) ∂policy.seed) = 1
    rw [lintegral_one, measure_univ]
  | succ n ih =>
    let M (x : CausalHistory R Y n) :=
      ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q n x/2))
    let m (y : Y) := ENNReal.ofReal (Real.exp (-actionLogRatio P Q (act n) y/2))
    have hm : Measurable m :=
      (((measurable_actionLogRatio P Q).comp (measurable_const.prodMk measurable_id)).neg.div_const
        2).exp.ennreal_ofReal
    have hM : Measurable M :=
      ((policy.measurable_logLikelihood P Q n).neg.div_const 2).exp.ennreal_ofReal
    have heq (z : CausalHistory R Y (n+1)) :
        ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q (n+1) z/2)) = M z.1 * m z.2 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      change -(policy.logLikelihood P Q n z.1 +
        actionLogRatio P Q (policy.next n z.1) z.2)/2 = _
      rw [hact]
      ring
    simp_rw [heq]
    change (∫⁻ z : CausalHistory R Y n × Y, M z.1 * m z.2 ∂(policy.historyLaw P n
      ⊗ₘ P.comap (policy.next n) (policy.next_measurable n))) = _
    have hMeas : Measurable (fun z : CausalHistory R Y n × Y => M z.1 * m z.2) :=
      (hM.comp measurable_fst).mul (hm.comp measurable_snd)
    rw [Measure.lintegral_compProd hMeas]
    have hInner (x : CausalHistory R Y n) :
        (∫⁻ y, M x * m y ∂(P.comap (policy.next n) (policy.next_measurable n)) x) =
          M x * halfAffinity P Q (act n) := by
      rw [Kernel.comap_apply, hact, lintegral_const_mul _ hm]
      rfl
    simp_rw [hInner]
    rw [lintegral_mul_const _ hM, ih, Finset.prod_range_succ]

/-- Pairwise sign errors in a deterministic probe have probability at
most the product of their single-action half-likelihood affinities. -/
theorem historyLaw_probe_sign_error_le (policy : CausalPolicy R Y A)
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (act : ℕ → A) (hact : ∀ n x, policy.next n x = act n) (n : ℕ) :
    policy.historyLaw P n {x | policy.logLikelihood P Q n x ≤ 0} ≤
      ∏ k ∈ Finset.range n, halfAffinity P Q (act k) := by
  let E := {x | policy.logLikelihood P Q n x ≤ 0}
  let M x := ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q n x/2))
  have hE : MeasurableSet E :=
    measurableSet_le (policy.measurable_logLikelihood P Q n) measurable_const
  rw [← policy.historyLaw_halfAffinity P Q act hact n]
  calc
    _ = ∫⁻ x, E.indicator (fun _ => (1:ℝ≥0∞)) x ∂policy.historyLaw P n := by
      rw [lintegral_indicator hE]
      simp [E]
    _ ≤ ∫⁻ x, M x ∂policy.historyLaw P n := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by
          change policy.logLikelihood P Q n x ≤ 0 at hx
          linarith))
      · rw [Set.indicator_of_notMem hx]
        exact bot_le

/-- A deterministic probe uses its prescribed action at each time, with
the same seed law as the adaptive policy. -/
def schedulePolicy (policy : CausalPolicy R Y A) (act : ℕ → A) : CausalPolicy R Y A where
  seed := policy.seed
  seed_probability := policy.seed_probability
  next := fun n _ => act n
  next_measurable := fun _ => measurable_const

private theorem logLikelihood_eq_schedule (policy : CausalPolicy R Y A)
    [MeasurableSingletonClass A] (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (act : ℕ → A) :
    ∀ n (x : CausalHistory R Y n), x ∈ policy.followedSchedule act n →
      policy.logLikelihood P Q n x = (policy.schedulePolicy act).logLikelihood P Q n x
  | 0, _, _ => rfl
  | n+1, x, hx => by
    have h : x.1 ∈ policy.followedSchedule act n ∧ policy.next n x.1 = act n :=
      hx.1
    change policy.logLikelihood P Q n x.1 + actionLogRatio P Q (policy.next n x.1) x.2 =
      (policy.schedulePolicy act).logLikelihood P Q n x.1 + actionLogRatio P Q (act n) x.2
    rw [logLikelihood_eq_schedule policy P Q act n x.1 h.1,h.2]

/-- For a first erroneous branch, all samples preceding the branch still
follow its intended schedule. The probability of such a branch event
with nonpositive pairwise score is bounded by the deterministic product. -/
theorem historyLaw_scheduled_branch_error_le (policy : CausalPolicy R Y A)
    [MeasurableSingletonClass A] (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (act : ℕ → A) (n : ℕ) {E : Set (CausalHistory R Y n)} (hEm : MeasurableSet E)
    (hSchedule : E ⊆ policy.followedSchedule act n)
    (hError : ∀ x ∈ E, policy.logLikelihood P Q n x ≤ 0) :
    policy.historyLaw P n E ≤ ∏ k ∈ Finset.range n, halfAffinity P Q (act k) := by
  let alt := policy.schedulePolicy act
  have hLaw := policy.restrict_historyLaw_followedSchedule_congr alt P P act rfl
    (fun _ _ _ => rfl) n
  have hMass := congrArg (fun ν : Measure (CausalHistory R Y n) => ν E) hLaw
  rw [Measure.restrict_apply hEm,Measure.restrict_apply hEm,
    Set.inter_eq_left.mpr hSchedule] at hMass
  have hsub : E ⊆ {x | alt.logLikelihood P Q n x ≤ 0} := by
    intro x hx
    change (policy.schedulePolicy act).logLikelihood P Q n x ≤ 0
    rw [← policy.logLikelihood_eq_schedule P Q act n x (hSchedule hx)]
    exact hError x hx
  rw [hMass]
  exact (measure_mono hsub).trans (alt.historyLaw_probe_sign_error_le P Q act (fun _ _ => rfl) n)

/-- If a specified action occurs repeatedly in the intended schedule,
each occurrence gives one factor of its affinity. -/
theorem historyLaw_scheduled_branch_error_le_pow (policy : CausalPolicy R Y A)
    [MeasurableSingletonClass A] (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ b, P b ≪ Q b) (hQP : ∀ b, Q b ≪ P b)
    (act : ℕ → A) (n : ℕ) (a : A) {E : Set (CausalHistory R Y n)} (hEm : MeasurableSet E)
    (hSchedule : E ⊆ policy.followedSchedule act n)
    (hError : ∀ x ∈ E, policy.logLikelihood P Q n x ≤ 0) :
    policy.historyLaw P n E ≤
      halfAffinity P Q a ^ (by classical exact ((Finset.range n).filter fun k => act k = a).card) := by
  classical
  refine (policy.historyLaw_scheduled_branch_error_le P Q act n hEm hSchedule hError).trans ?_
  calc
    _ ≤ ∏ k ∈ Finset.range n, if act k = a then halfAffinity P Q a else 1 := by
      apply Finset.prod_le_prod
      intro k _
      by_cases h : act k = a
      · simp [h]
      · simpa [h] using (halfAffinity_le_one P Q (act k) (hPQ _) (hQP _)).1
    _ = _ := by rw [← Finset.prod_filter]; simp

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
