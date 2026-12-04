module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedMean
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private theorem sum_survival_probability_le_mean (μ : Measure Ω) [IsFiniteMeasure μ]
    {τ : Ω → ℕ} (hτ : Measurable τ) (hτI : Integrable (fun ω => (τ ω : ℝ)) μ)
    (N : ℕ) : (∑ n ∈ Finset.range N, μ.real {ω | n < τ ω}) ≤ ∫ ω, (τ ω : ℝ) ∂μ := by
  let f (n : ℕ) : Ω → ℝ := {ω | n < τ ω}.indicator 1
  have hE (n : ℕ) : MeasurableSet {ω | n < τ ω} := measurableSet_lt measurable_const hτ
  have hI (n : ℕ) : Integrable (f n) μ := (integrable_const (1 : ℝ)).indicator (hE n)
  have hsum (ω : Ω) : (∑ n ∈ Finset.range N, f n ω) ≤ (τ ω:ℝ) := by
    simp only [f, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc := Finset.card_le_card (show (Finset.range N).filter (fun n => n < τ ω) ⊆
      Finset.range (τ ω) from fun _ hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)
    rw [Finset.card_range] at hc
    exact_mod_cast hc
  calc
    _ = ∑ n ∈ Finset.range N, ∫ ω, f n ω ∂μ := by
      apply Finset.sum_congr rfl
      intro n _
      rw [show f n = {ω | n < τ ω}.indicator (fun _ => (1:ℝ)) from rfl,
        integral_indicator (hE n), setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ ω, ∑ n ∈ Finset.range N, f n ω ∂μ := (integral_finsetSum _ fun n _ => hI n).symm
    _ ≤ _ := integral_mono (integrable_finsetSum _ fun n _ => hI n) hτI hsum

private theorem finite_orthogonal_sum_sq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hLp : ∀ n, MemLp (X n) 2 μ)
    (hMean : ∀ n, (∫ ω, X n ω ∂μ) = 0)
    (hCross : ∀ i j, i ≠ j → (∫ ω, X i ω * X j ω ∂μ) = 0) (N : ℕ) :
    (∫ ω, (∑ n ∈ Finset.range N, X n ω)^2 ∂μ) =
      ∑ n ∈ Finset.range N, ∫ ω, (X n ω)^2 ∂μ := by
  have hLpSum := memLp_finsetSum (Finset.range N) fun n _ => hLp n
  have hMeanSum : (∫ ω, ∑ n ∈ Finset.range N, X n ω ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun n _ => (hLp n).integrable (by norm_num))]
    simp [hMean]
  have hCovZero i j (hij : i ≠ j) : covariance (X i) (X j) μ = 0 := by
    rw [covariance_eq_sub (hLp i) (hLp j)]
    simp [Pi.mul_apply, hMean, hCross i j hij]
  have hVar := variance_fun_sum' (s := Finset.range N) (X := X) (fun n _ => hLp n)
  rw [variance_eq_integral hLpSum.aemeasurable, hMeanSum] at hVar
  simp only [sub_zero] at hVar
  rw [hVar]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_eq_single_of_mem n hn]
  · rw [covariance_self (hLp n).aemeasurable, variance_eq_integral (hLp n).aemeasurable, hMean]
    simp only [sub_zero]
  · intro j _ hne
    exact hCovZero n j hne.symm

/-- Wald's second-moment bound for stopped, orthogonal centered increments.
The increments are already masked to zero after the stop. The bound uses
only the first moment of the stopping time. -/
theorem stopped_orthogonal_sum_memLp_and_sq_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {τ : Ω → ℕ} (hτ : Measurable τ) (hτI : Integrable (fun ω => (τ ω : ℝ)) μ)
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hLp : ∀ n, MemLp (X n) 2 μ)
    (hMean : ∀ n, (∫ ω, X n ω ∂μ) = 0)
    (hCross : ∀ i j, i ≠ j → (∫ ω, X i ω * X j ω ∂μ) = 0)
    (hMask : ∀ n ω, τ ω ≤ n → X n ω = 0)
    {v : ℝ} (hv : 0 ≤ v)
    (hEnergy : ∀ n, (∫ ω, (X n ω)^2 ∂μ) ≤ v * μ.real {ω | n < τ ω}) :
    MemLp (stoppedSum τ X) 2 μ ∧
    (∫ ω, (stoppedSum τ X ω)^2 ∂μ) ≤ v * ∫ ω, (τ ω:ℝ) ∂μ := by
  let f (N : ℕ) (ω : Ω) := ENNReal.ofReal ((∑ n ∈ Finset.range N, X n ω)^2)
  have hf (N : ℕ) : Measurable (f N) :=
    ((Finset.measurable_fun_sum (Finset.range N) fun n _ => hX n).pow_const (2:ℕ)).ennreal_ofReal
  have hF (N : ℕ) : (∫⁻ ω, f N ω ∂μ) ≤ ENNReal.ofReal (v * ∫ ω, (τ ω:ℝ) ∂μ) := by
    have hLpN := memLp_finsetSum (Finset.range N) fun n _ => hLp n
    rw [show (∫⁻ ω, f N ω ∂μ) = ENNReal.ofReal (∫ ω, (∑ n ∈ Finset.range N, X n ω)^2 ∂μ) from
      (ofReal_integral_eq_lintegral_ofReal hLpN.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).symm]
    apply ENNReal.ofReal_le_ofReal
    rw [finite_orthogonal_sum_sq μ X hLp hMean hCross N]
    calc
      _ ≤ ∑ n ∈ Finset.range N, v * μ.real {ω | n < τ ω} := Finset.sum_le_sum fun n _ => hEnergy n
      _ = v * (∑ n ∈ Finset.range N, μ.real {ω | n < τ ω}) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_survival_probability_le_mean μ hτ hτI N) hv
  have hEvt ω : ∀ᶠ N : ℕ in atTop, f N ω = ENNReal.ofReal ((stoppedSum τ X ω)^2) := by
    filter_upwards [eventually_ge_atTop (τ ω)] with N hN
    have hsum : (∑ n ∈ Finset.range (τ ω), X n ω) = ∑ n ∈ Finset.range N, X n ω := by
      apply Finset.sum_subset (Finset.range_mono hN)
      intro n _ hn
      exact hMask n ω (Nat.le_of_not_gt fun hlt => hn (Finset.mem_range.mpr hlt))
    simp only [f, stoppedSum, hsum]
  have hlim (ω : Ω) : (atTop.liminf fun N => f N ω) = ENNReal.ofReal ((stoppedSum τ X ω)^2) := by
    have heq : (fun N => f N ω) =ᶠ[atTop] fun _ => ENNReal.ofReal ((stoppedSum τ X ω)^2) := hEvt ω
    exact (tendsto_const_nhds.congr' heq.symm).liminf_eq
  have hFatou := lintegral_liminf_le (μ := μ) (u := (atTop : Filter ℕ)) hf
  have hlimit : (atTop.liminf fun N => ∫⁻ ω, f N ω ∂μ) ≤ ENNReal.ofReal (v * ∫ ω, (τ ω:ℝ) ∂μ) := by
    rw [liminf_eq_iSup_iInf_of_nat]
    exact iSup_le fun n => iInf_le_of_le n (iInf_le_of_le (le_refl n) (hF n))
  have hL : (∫⁻ ω, ENNReal.ofReal ((stoppedSum τ X ω)^2) ∂μ) ≤
      ENNReal.ofReal (v * ∫ ω, (τ ω:ℝ) ∂μ) :=
    (by simpa only [hlim] using hFatou.trans hlimit)
  have hMeas := measurable_stoppedSum hτ hX
  have hNonneg : 0 ≤ᵐ[μ] fun ω => (stoppedSum τ X ω)^2 :=
    ae_of_all _ (fun _ => sq_nonneg _)
  have hInt : Integrable (fun ω => (stoppedSum τ X ω)^2) μ := by
    refine ⟨(hMeas.pow_const (2:ℕ)).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal hNonneg).mpr (hL.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨(memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).2 hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    ((measurable_stoppedSum hτ hX).pow_const (2:ℕ)).aestronglyMeasurable]
  have hR : 0 ≤ v * ∫ ω, (τ ω:ℝ) ∂μ := mul_nonneg hv (integral_nonneg fun _ => by positivity)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hL).trans_eq (ENNReal.toReal_ofReal hR)

/-- A predictable survival event may be used to stop a martingale-difference
sum. The conditional mean and second-moment assumptions are required only
while the process is still running. -/
theorem stopped_conditional_sum_memLp_and_sq_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Filtration ℕ mΩ) (τ : Ω → ℕ) (hτ : Measurable τ)
    (hτI : Integrable (fun ω => (τ ω:ℝ)) μ) (X : ℕ → Ω → ℝ)
    (hAdapt : ∀ n, StronglyMeasurable[G (n+1)] (X n))
    (hLp : ∀ n, MemLp (X n) 2 μ)
    (hSurvive : ∀ n, MeasurableSet[G n] {ω | n < τ ω})
    (hMean : ∀ n, μ[X n | G n] =ᵐ[μ.restrict {ω | n < τ ω}] 0)
    {v : ℝ} (hv : 0 ≤ v)
    (hSecond : ∀ n, μ[(fun ω => (X n ω)^2) | G n] ≤ᵐ[μ.restrict {ω | n < τ ω}]
      (fun _ => v)) :
    MemLp (stoppedSum τ X) 2 μ ∧
    (∫ ω, (stoppedSum τ X ω)^2 ∂μ) ≤ v * ∫ ω, (τ ω:ℝ) ∂μ := by
  let E (n : ℕ) := {ω | n < τ ω}
  let D (n : ℕ) := (E n).indicator (X n)
  have hE (n : ℕ) : MeasurableSet (E n) := G.le n _ (hSurvive n)
  have hDA (n : ℕ) : StronglyMeasurable[G (n+1)] (D n) := by
    let _ : MeasurableSpace Ω := G (n+1)
    exact (hAdapt n).indicator (G.mono (Nat.le_succ n) _ (hSurvive n))
  have hDM (n : ℕ) : Measurable (D n) := ((hDA n).mono (G.le (n+1))).measurable
  have hDLp (n : ℕ) : MemLp (D n) 2 μ := (hLp n).indicator (hE n).nullMeasurableSet
  have hCond (n : ℕ) : μ[D n | G n] =ᵐ[μ] 0 := by
    have h1 := condExp_indicator ((hLp n).integrable (by norm_num)) (hSurvive n)
    change μ[D n | G n] =ᵐ[μ] (E n).indicator (μ[X n | G n]) at h1
    apply h1.trans
    have h2 := (ae_restrict_iff' (hE n)).mp (hMean n)
    filter_upwards [h2] with ω hω
    by_cases h : ω ∈ E n
    · simpa [Set.indicator_of_mem h] using hω h
    · simp [Set.indicator_of_notMem h]
  have hDmean (n : ℕ) : (∫ ω, D n ω ∂μ) = 0 := by
    rw [← integral_condExp (G.le n), integral_congr_ae (hCond n)]
    change (∫ _ : Ω, (0:ℝ) ∂μ) = 0
    exact integral_zero Ω ℝ
  have hCrossLT (i j : ℕ) (hij : i < j) : (∫ ω, D i ω * D j ω ∂μ) = 0 := by
    have hm : StronglyMeasurable[G j] (D i) := (hDA i).mono (G.mono hij)
    have hprod := (hDLp i).integrable_mul (hDLp j)
    have hpull := condExp_mul_of_stronglyMeasurable_left hm hprod
      ((hDLp j).integrable (by norm_num))
    have hzero : μ[D i * D j | G j] =ᵐ[μ] 0 := by
      filter_upwards [hpull,hCond j] with ω h1 h2
      simpa [Pi.mul_apply,h2] using h1
    change (∫ ω, (D i * D j) ω ∂μ) = 0
    rw [← integral_condExp (G.le j), integral_congr_ae hzero]
    change (∫ _ : Ω, (0:ℝ) ∂μ) = 0
    exact integral_zero Ω ℝ
  have hCross (i j : ℕ) (hij : i ≠ j) : (∫ ω, D i ω * D j ω ∂μ) = 0 := by
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact hCrossLT i j hij
    · simpa only [mul_comm] using hCrossLT j i hji
  have hEnergy (n : ℕ) : (∫ ω, (D n ω)^2 ∂μ) ≤ v * μ.real (E n) := by
    calc
      _ = ∫ ω in E n, (X n ω)^2 ∂μ := by
        rw [← integral_indicator (hE n)]
        apply integral_congr_ae
        apply ae_of_all
        intro ω
        by_cases h : ω ∈ E n <;> simp [D,h]
      _ = ∫ ω in E n, μ[(fun y => (X n y)^2) | G n] ω ∂μ :=
        (setIntegral_condExp (G.le n) (hLp n).integrable_sq (hSurvive n)).symm
      _ ≤ ∫ _ω in E n, v ∂μ :=
        integral_mono_ae integrable_condExp.integrableOn (integrable_const _) (hSecond n)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hEq (ω : Ω) : stoppedSum τ X ω = stoppedSum τ D ω := by
    apply Finset.sum_congr rfl
    intro n hn
    symm
    exact Set.indicator_of_mem (Finset.mem_range.mp hn) _
  rw [funext hEq]
  exact stopped_orthogonal_sum_memLp_and_sq_le μ hτ hτI D hDM hDLp hDmean hCross
    (fun n ω h => Set.indicator_of_notMem (not_lt.mpr h) _) hv hEnergy

/-- The stopped second-moment bound on pre-masked orthogonal increments. -/
theorem stopped_orthogonal_sum_sq_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {τ : Ω → ℕ} (hτ : Measurable τ) (hτI : Integrable (fun ω => (τ ω : ℝ)) μ)
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hLp : ∀ n, MemLp (X n) 2 μ)
    (hMean : ∀ n, (∫ ω, X n ω ∂μ) = 0)
    (hCross : ∀ i j, i ≠ j → (∫ ω, X i ω * X j ω ∂μ) = 0)
    (hMask : ∀ n ω, τ ω ≤ n → X n ω = 0)
    {v : ℝ} (hv : 0 ≤ v)
    (hEnergy : ∀ n, (∫ ω, (X n ω)^2 ∂μ) ≤ v * μ.real {ω | n < τ ω}) :
    (∫ ω, (stoppedSum τ X ω)^2 ∂μ) ≤ v * ∫ ω, (τ ω:ℝ) ∂μ :=
  (stopped_orthogonal_sum_memLp_and_sq_le μ hτ hτI X hX hLp hMean hCross hMask hv hEnergy).2

/-- The stopped second-moment bound with predictable survival. -/
theorem stopped_conditional_sum_sq_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Filtration ℕ mΩ) (τ : Ω → ℕ) (hτ : Measurable τ)
    (hτI : Integrable (fun ω => (τ ω:ℝ)) μ) (X : ℕ → Ω → ℝ)
    (hAdapt : ∀ n, StronglyMeasurable[G (n+1)] (X n))
    (hLp : ∀ n, MemLp (X n) 2 μ)
    (hSurvive : ∀ n, MeasurableSet[G n] {ω | n < τ ω})
    (hMean : ∀ n, μ[X n | G n] =ᵐ[μ.restrict {ω | n < τ ω}] 0)
    {v : ℝ} (hv : 0 ≤ v)
    (hSecond : ∀ n, μ[(fun ω => (X n ω)^2) | G n] ≤ᵐ[μ.restrict {ω | n < τ ω}]
      (fun _ => v)) :
    (∫ ω, (stoppedSum τ X ω)^2 ∂μ) ≤ v * ∫ ω, (τ ω:ℝ) ∂μ :=
  (stopped_conditional_sum_memLp_and_sq_le μ G τ hτ hτI X hAdapt hLp hSurvive hMean hv hSecond).2

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
