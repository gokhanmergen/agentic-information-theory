module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PolicyRealization
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroProbe
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroStoppedMoments
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.Deficit

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {R Y : Type u} {A : Type*}
  [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A] [Fintype A]

/-- Second moment of the centered log-likelihood at the end of a
deterministic planned route. Each summand uses the specified action. -/
theorem historyLaw_scheduled_score_moment (policy : CausalPolicy R Y A)
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ a, P a ≪ Q a) (hL2 : ∀ a, MemLp (llr (P a) (Q a)) 2 (P a))
    {v : ℝ} (hv : 0 ≤ v) (hVar : ∀ a, variance (llr (P a) (Q a)) (P a) ≤ v)
    (act : ℕ → A) (n : ℕ) :
    let p := policy.schedulePolicy act
    let m := ∑ j ∈ Finset.range n, (klDiv (P (act j)) (Q (act j))).toReal
    let f (x : CausalHistory R Y n) := (p.logLikelihood P Q n x-m)^2
    Integrable f (p.historyLaw P n) ∧ (∫ x, f x ∂p.historyLaw P n) ≤ v*n := by
  dsimp only
  let p := policy.schedulePolicy act
  let tr := CausalTrace.realizedTrace (R := R) (Y := Y)
  let μ := p.realizedLaw P
  have hLaw : tr.HasCausalLaw μ p P := p.realizedLaw_hasCausalLaw P
  let Z := CausalPolicy.actionLogRatio P Q
  let avg (a : A) := ∫ y, Z a y ∂P a
  let W (a : A) (y : Y) := Z a y - avg a
  have hZm := CausalPolicy.measurable_actionLogRatio P Q
  have hAvg : Measurable avg :=
    hZm.stronglyMeasurable.integral_kernel_prod_right' (κ := P) |>.measurable
  have hm : Measurable (Function.uncurry W) := hZm.sub (hAvg.comp measurable_fst)
  have hZllr a : Z a =ᵐ[P a] llr (P a) (Q a) := CausalPolicy.actionLogRatio_eq_llr P Q a (hPQ a)
  have hZLp a : MemLp (Z a) 2 (P a) := (hL2 a).ae_eq (hZllr a).symm
  have havg a : avg a = (klDiv (P a) (Q a)).toReal := by
    unfold avg
    rw [integral_congr_ae (hZllr a), toReal_klDiv_of_measure_eq (hPQ a) (by simp)]
  have hWLp a : MemLp (W a) 2 (P a) := (hZLp a).sub (memLp_const _)
  have hZero a : (∫ y, W a y ∂P a) = 0 := by
    change (∫ y, Z a y - avg a ∂P a) = 0
    rw [integral_sub ((hZLp a).integrable (by norm_num)) (integrable_const _)]
    simp [avg]
  have hsq a : (∫ y, (W a y)^2 ∂P a) ≤ v := by
    have h := hVar a
    rw [variance_eq_integral (hL2 a).aemeasurable] at h
    refine Eq.trans_le (integral_congr_ae ?_) h
    filter_upwards [hZllr a] with y hy
    simp only [W, hy, avg, integral_congr_ae (hZllr a)]
  have hsurv (t : ℕ) : MeasurableSet[tr.historySigma t] {ω | t < n} :=
    @MeasurableSet.const _ _ _
  obtain ⟨hLp,hInt⟩ := tr.stopped_causal_centered_reward_memLp p P hLaw (fun _ => n)
    measurable_const (integrable_const _) hsurv hm hWLp hZero hv hsq
  let f (x : CausalHistory R Y n) := (p.logLikelihood P Q n x -
    ∑ j ∈ Finset.range n, (klDiv (P (act j)) (Q (act j))).toReal)^2
  have hfm : Measurable f := ((p.measurable_logLikelihood P Q n).sub measurable_const).pow_const _
  have hEq (ω) : f (tr.atTime n ω) = (stoppedSum (fun _ => n) (tr.sampledReward p W) ω)^2 := by
    unfold f
    rw [tr.logLikelihood_eq_sum p P Q n ω]
    congr 1
    rw [stoppedSum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change tr.sampledReward p Z j ω - (klDiv (P (act j)) (Q (act j))).toReal =
      Z (act j) (tr.atTime (j+1) ω).2 - avg (act j)
    rw [havg]
    rfl
  have hi : Integrable (fun ω => f (tr.atTime n ω)) μ :=
    hLp.integrable_sq.congr (ae_of_all _ fun ω => (hEq ω).symm)
  rw [← hLaw.map_atTime n]
  refine ⟨(integrable_map_measure hfm.aestronglyMeasurable
    (tr.measurable_atTime n).aemeasurable).mpr hi,?_⟩
  rw [integral_map (tr.measurable_atTime n).aemeasurable hfm.aestronglyMeasurable]
  simp_rw [hEq]
  have hu : μ.real univ = 1 := by simp [measureReal_def]
  simpa only [integral_const, hu, one_smul] using hInt

/-- Chebyshev's bound for the leaf-verification failure of a route.
Only histories that actually followed the specified route are counted. -/
theorem historyLaw_scheduled_leaf_failure_le (policy : CausalPolicy R Y A)
    [MeasurableSingletonClass A]
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ a, P a ≪ Q a) (hL2 : ∀ a, MemLp (llr (P a) (Q a)) 2 (P a))
    {v : ℝ} (hv : 0 ≤ v) (hVar : ∀ a, variance (llr (P a) (Q a)) (P a) ≤ v)
    (act : ℕ → A) (n : ℕ) {E : Set (CausalHistory R Y n)} (hEm : MeasurableSet E)
    (hSchedule : E ⊆ policy.followedSchedule act n)
    {threshold gap : ℝ} (hGap : 0 < gap)
    (hMean : threshold + gap ≤
      ∑ j ∈ Finset.range n, (klDiv (P (act j)) (Q (act j))).toReal)
    (hScore : ∀ x ∈ E, policy.logLikelihood P Q n x ≤ threshold) :
    (policy.historyLaw P n).real E ≤ v*n/gap^2 := by
  let p := policy.schedulePolicy act
  let m := ∑ j ∈ Finset.range n, (klDiv (P (act j)) (Q (act j))).toReal
  let f (x : CausalHistory R Y n) := (p.logLikelihood P Q n x-m)^2
  obtain ⟨hf, hInt⟩ := policy.historyLaw_scheduled_score_moment P Q hPQ hL2 hv hVar act n
  have hLaw := policy.restrict_historyLaw_followedSchedule_congr p P P act rfl (fun _ _ _ => rfl) n
  have hMass := congrArg (fun μ : Measure (CausalHistory R Y n) => μ E) hLaw
  rw [Measure.restrict_apply hEm, Measure.restrict_apply hEm, Set.inter_eq_left.mpr hSchedule] at hMass
  have hbound (x : CausalHistory R Y n) (hx : x ∈ E) : 1 ≤ f x/gap^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hGap)).mpr
    have he := policy.logLikelihood_eq_schedule P Q act n x (hSchedule hx)
    have hlt : p.logLikelihood P Q n x ≤ threshold := he ▸ hScore x hx
    dsimp only [f]
    have hrest : p.logLikelihood P Q n x - m ≤ -gap := by linarith only [hlt,hMean]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hrest)
      (by linarith only [hrest,hGap] : 0 ≤ -(p.logLikelihood P Q n x-m) + gap)]
  have hMeas := (hf.div_const (gap^2)).measure_le_integral
    (ae_of_all _ fun _ => div_nonneg (sq_nonneg _) (sq_nonneg gap)) hbound
  have hnonneg : 0 ≤ ∫ x, f x/gap^2 ∂p.historyLaw P n :=
    integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg gap)
  have hReal := ENNReal.toReal_le_of_le_ofReal hnonneg hMeas
  rw [measureReal_def, hMass]
  exact hReal.trans (by rw [integral_div]; exact div_le_div_of_nonneg_right hInt (sq_nonneg gap))

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
