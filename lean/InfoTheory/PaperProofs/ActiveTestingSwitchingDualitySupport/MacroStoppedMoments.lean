module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedVariance
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConstantActionEpoch
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseAProbability
public import Mathlib.InformationTheory.KullbackLeibler.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace Y] [MeasurableSpace A] [Fintype A]

omit [Fintype A] in
private theorem sampledReward_adapted (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) {Z : A → Y → ℝ}
    (hZ : Measurable (Function.uncurry Z)) (n : ℕ) :
    Measurable[tr.historySigma (n + 1)] (tr.sampledReward policy Z n) :=
  (hZ.comp (((policy.next_measurable n).comp measurable_fst).prodMk
    measurable_snd)).comp (comap_measurable (tr.atTime (n + 1)))

/-- The conditional expectation of a causal sample reward is exactly its
integral against the observation kernel at the predictable action. -/
theorem condExp_sampledReward (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (P : Kernel A Y) [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : tr.HasCausalLaw μ policy P) {Z : A → Y → ℝ}
    (hZ : Measurable (Function.uncurry Z)) (hZi : ∀ a, Integrable (Z a) (P a)) (n : ℕ) :
    Integrable (tr.sampledReward policy Z n) μ ∧
      μ[tr.sampledReward policy Z n | tr.historySigma n] =ᵐ[μ] tr.meanReward policy P Z n := by
  classical
  let B := ∑ a : A, ∫⁻ y, ‖Z a y‖ₑ ∂(P a)
  have hB : B ≠ ∞ := ENNReal.sum_ne_top.2 fun a _ => (hZi a).hasFiniteIntegral.ne
  have habs (a : A) : (∫⁻ y, ‖Z a y‖ₑ ∂(P a)) ≤ B :=
    Finset.single_le_sum (f := fun b : A => ∫⁻ y, ‖Z b y‖ₑ ∂(P b))
      (fun _ _ => bot_le) (Finset.mem_univ a)
  have hC (E : Set Ω) (hE : MeasurableSet[tr.historySigma n] E) :=
    tr.causal_step_on_event policy P hμ hZ hB habs n hE
  have hSm := ((tr.sampledReward_adapted policy hZ n).mono (tr.historySigma_le (n + 1)) le_rfl)
  have hSi : Integrable (tr.sampledReward policy Z n) μ := by
    refine ⟨hSm.aestronglyMeasurable, ?_⟩
    have hb := (hC Set.univ MeasurableSet.univ).1
    rw [Measure.restrict_univ, measure_univ, mul_one] at hb
    exact hb.trans_lt hB.lt_top
  have hmean : Measurable[tr.historySigma n] (tr.meanReward policy P Z n) :=
    (hZ.stronglyMeasurable.integral_kernel_prod_right' (κ := P)).measurable.comp
      ((policy.next_measurable n).comp (comap_measurable (tr.atTime n)))
  have hMeanI : Integrable (tr.meanReward policy P Z n) μ := by
    refine ⟨(hmean.mono (tr.historySigma_le n) le_rfl).aestronglyMeasurable, ?_⟩
    calc
      (∫⁻ ω, ‖tr.meanReward policy P Z n ω‖ₑ ∂μ) ≤ ∫⁻ _ω, B ∂μ :=
        lintegral_mono fun ω => (eNorm_integral_le_lintegral_eNorm _).trans
          (habs (policy.next n (tr.atTime n ω)))
      _ = B := by simp
      _ < ∞ := hB.lt_top
  exact ⟨hSi, (ae_eq_condExp_of_forall_setIntegral_eq (tr.historySigma_le n) hSi
    (fun _ _ _ => hMeanI.integrableOn) (fun E hE _ => (hC E hE).2.symm)
    hmean.stronglyMeasurable.aestronglyMeasurable).symm⟩

/-- Stopping centered causal rewards with finite second moments preserves
square integrability and the stopped variance bound. -/
theorem stopped_causal_centered_reward_memLp
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (P : Kernel A Y) [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : tr.HasCausalLaw μ policy P) (τ : Ω → ℕ) (hτ : Measurable τ)
    (hτI : Integrable (fun ω => (τ ω : ℝ)) μ)
    (hSurvive : ∀ n, MeasurableSet[tr.historySigma n] {ω | n < τ ω})
    {Z : A → Y → ℝ} (hZ : Measurable (Function.uncurry Z))
    (hZLp : ∀ a, MemLp (Z a) 2 (P a)) (hZero : ∀ a, (∫ y, Z a y ∂(P a)) = 0)
    {v : ℝ} (hv : 0 ≤ v) (hVar : ∀ a, (∫ y, (Z a y)^2 ∂(P a)) ≤ v) :
    MemLp (stoppedSum τ (tr.sampledReward policy Z)) 2 μ ∧
    (∫ ω, (stoppedSum τ (tr.sampledReward policy Z) ω)^2 ∂μ) ≤
      v * ∫ ω, (τ ω : ℝ) ∂μ := by
  let W : A → Y → ℝ := fun a y => (Z a y)^2
  have hW : Measurable (Function.uncurry W) := hZ.pow_const (2 : ℕ)
  have hWi : ∀ a, Integrable (W a) (P a) := fun a => (hZLp a).integrable_sq
  have hstep n := tr.condExp_sampledReward policy P hμ hZ
    (fun a => (hZLp a).integrable (by norm_num)) n
  have hsq n := tr.condExp_sampledReward policy P hμ hW hWi n
  refine stopped_conditional_sum_memLp_and_sq_le μ tr.historyFiltration τ hτ hτI
    (tr.sampledReward policy Z) (fun n => (tr.sampledReward_adapted policy hZ n).stronglyMeasurable)
    (fun n => (memLp_two_iff_integrable_sq (hstep n).1.aestronglyMeasurable).2 (hsq n).1)
    hSurvive ?_ hv ?_
  · intro n
    refine ae_restrict_of_ae ((hstep n).2.trans (ae_of_all _ fun ω => ?_))
    exact hZero (policy.next n (tr.atTime n ω))
  · intro n
    refine ae_restrict_of_ae ((hsq n).2.mono fun ω hω => ?_)
    change μ[tr.sampledReward policy W n | tr.historySigma n] ω ≤ v
    rw [hω]
    exact hVar (policy.next n (tr.atTime n ω))

omit [Fintype A] in
private theorem firstRun_survive [MeasurableSingletonClass A]
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (τ : Ω → ℕ) (a : A) (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n})
    (n : ℕ) :
    MeasurableSet[tr.historySigma n] {ω | n < tr.initialRunExit policy τ a ω} := by
  have hEq : {ω | n < tr.initialRunExit policy τ a ω} =
      (⋃ k : Fin (n+1), {ω | tr.initialRunExit policy τ a ω = k.val})ᶜ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · intro h ⟨k,hk⟩
      omega
    · intro h
      by_contra hn
      let k : Fin (n+1) := ⟨tr.initialRunExit policy τ a ω, Nat.lt_succ_of_le (Nat.le_of_not_gt hn)⟩
      exact h ⟨k,rfl⟩
  rw [hEq]
  exact (MeasurableSet.iUnion fun k : Fin (n+1) =>
    tr.historyFiltration.mono (Nat.le_of_lt_succ k.isLt) _
      (tr.measurableSet_initialRunExit_slice policy τ a hτ k)).compl

omit [Fintype A] in
theorem measurable_initialRunExit [MeasurableSingletonClass A]
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (τ : Ω → ℕ) (a : A) (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n}) :
    Measurable (tr.initialRunExit policy τ a) :=
  measurable_to_countable' fun n =>
    tr.historySigma_le n _ (tr.measurableSet_initialRunExit_slice policy τ a hτ n)

/-- The logarithmic likelihood along the initial run is integrable. Its
centered part has second moment at most the uniform action variance times
the expected run length. Assumption (A2) supplies the single-action moments. -/
theorem initialRunExit_llr_memLp [MeasurableSingletonClass A]
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hμ : tr.HasCausalLaw μ policy P)
    (hPQ : ∀ b, P b ≪ Q b)
    (hL2 : ∀ b, MemLp (llr (P b) (Q b)) 2 (P b))
    {v : ℝ} (hv : 0 ≤ v) (hVar : ∀ b, variance (llr (P b) (Q b)) (P b) ≤ v)
    (τ : Ω → ℕ) (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n})
    (hτI : Integrable (fun ω => (τ ω : ℝ)) μ) (a : A) :
    let σ := tr.initialRunExit policy τ a
    let S := fun ω => policy.logLikelihood P Q (σ ω) (tr.atTime (σ ω) ω)
    let D := (InformationTheory.klDiv (P a) (Q a)).toReal
    Integrable S μ ∧ MemLp (fun ω => S ω - (σ ω : ℝ)*D) 2 μ ∧
      (∫ ω, (S ω - (σ ω : ℝ)*D)^2 ∂μ) ≤ v * ∫ ω, (σ ω : ℝ) ∂μ := by
  dsimp only
  let σ := tr.initialRunExit policy τ a
  let Z := CausalPolicy.actionLogRatio P Q
  let m (b : A) := ∫ y, Z b y ∂(P b)
  let W (b : A) (y : Y) := Z b y - m b
  have hZm := CausalPolicy.measurable_actionLogRatio P Q
  have hm : Measurable m :=
    hZm.stronglyMeasurable.integral_kernel_prod_right' (κ := P) |>.measurable
  have hWm : Measurable (Function.uncurry W) := hZm.sub (hm.comp measurable_fst)
  have hZllr (b : A) : Z b =ᵐ[P b] llr (P b) (Q b) :=
    CausalPolicy.actionLogRatio_eq_llr P Q b (hPQ b)
  have hZLp (b : A) : MemLp (Z b) 2 (P b) := (hL2 b).ae_eq (hZllr b).symm
  have hmKL (b : A) : m b = (InformationTheory.klDiv (P b) (Q b)).toReal := by
    change (∫ y, Z b y ∂(P b)) = _
    rw [integral_congr_ae (hZllr b),
      InformationTheory.toReal_klDiv_of_measure_eq (hPQ b) (by simp)]
  have hWLp (b : A) : MemLp (W b) 2 (P b) := (hZLp b).sub (memLp_const _)
  have hZero (b : A) : (∫ y, W b y ∂(P b)) = 0 := by
    change (∫ y, Z b y - m b ∂(P b)) = 0
    rw [integral_sub ((hZLp b).integrable (by norm_num)) (integrable_const _)]
    simp [m]
  have hSecond (b : A) : (∫ y, (W b y)^2 ∂(P b)) ≤ v := by
    have hVb := hVar b
    rw [variance_eq_integral (hL2 b).aemeasurable] at hVb
    have hmean := integral_congr_ae (hZllr b)
    apply le_trans _ hVb
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hZllr b] with y hy
    simp only [W, hy, m, hmean]
  have hσ : Measurable σ := tr.measurable_initialRunExit policy τ a hτ
  have hσI : Integrable (fun ω => (σ ω : ℝ)) μ := hτI.mono'
    (measurable_of_countable (fun n : ℕ => (n : ℝ)) |>.comp hσ |>.aestronglyMeasurable)
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast tr.initialRunExit_le_stop policy τ a ω)
  obtain ⟨hWL, hWE⟩ := tr.stopped_causal_centered_reward_memLp policy P hμ σ hσ hσI
    (tr.firstRun_survive policy τ a hτ) hWm hWLp hZero hv hSecond
  let S := fun ω => policy.logLikelihood P Q (σ ω) (tr.atTime (σ ω) ω)
  have hSfun : ∀ ω, tr.cumulativeReward policy Z (σ ω) ω = S ω := by
    have he (n : ℕ) (x : CausalHistory R Y n) :
        historyReward policy Z n x = policy.logLikelihood P Q n x := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change historyReward policy Z n x.1 + Z (policy.next n x.1) x.2 =
          policy.logLikelihood P Q n x.1 + Z (policy.next n x.1) x.2
        rw [ih]
    exact fun ω => he (σ ω) (tr.atTime (σ ω) ω)
  have hEq : stoppedSum σ (tr.sampledReward policy W) =
      fun ω => S ω - (σ ω : ℝ)*(InformationTheory.klDiv (P a) (Q a)).toReal := by
    funext ω
    unfold stoppedSum
    calc
      _ = ∑ n ∈ Finset.range (σ ω), (tr.sampledReward policy Z n ω - m a) := by
        apply Finset.sum_congr rfl
        intro n hn
        have ha := tr.initialRunExit_next_eq policy τ a ω (Finset.mem_range.mp hn)
        change Z (policy.next n (tr.atTime (n+1) ω).1) (tr.atTime (n+1) ω).2 -
          m (policy.next n (tr.atTime (n+1) ω).1) = _
        rw [tr.coherent, ha]
        simp only [sampledReward, tr.coherent, ha]
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← tr.cumulativeReward_eq_sum, hSfun,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, hmKL]
  rw [hEq] at hWL
  refine ⟨?_, hWL, ?_⟩
  · have h := (hWL.integrable (by norm_num)).add
      (hσI.mul_const (InformationTheory.klDiv (P a) (Q a)).toReal)
    exact h.congr (ae_of_all _ fun ω => sub_add_cancel _ _)
  · rw [hEq] at hWE
    exact hWE

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
