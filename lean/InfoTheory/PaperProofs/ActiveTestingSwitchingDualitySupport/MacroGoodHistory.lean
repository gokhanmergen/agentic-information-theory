module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroContinuationBudgets

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u

variable {Ω A : Type*} {R Y : Type u} {I H : Type*}
  [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y]
  [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [Fintype I] [Fintype H]

private theorem integral_toReal_of_budget {μ : Measure Ω} {E : Set Ω} {f : Ω → ℝ≥0∞}
    (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hb : (∫⁻ ω in E, f ω ∂μ) ≤ ENNReal.ofReal B) :
    IntegrableOn (fun ω => (f ω).toReal) E μ ∧ (∫ ω in E, (f ω).toReal ∂μ) ≤ B := by
  have hfin := (hb.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin, ?_⟩
  rw [integral_toReal hf.aemeasurable (ae_lt_top hf hfin)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hB)

/-- The stopped-history exceptional set with all four tests evaluated from
the causal laws. The three nonnegative inputs are tests of the actual
future trajectory for own error, remaining normalized cost, and deciding
for the current hypothesis under a rival. Their budgets are on the
original trajectory laws. -/
theorem initialRunExit_bad_history_bound
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (P : H → Kernel A Y) [∀ i, IsMarkovKernel (P i)]
    (μ : H → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, tr.HasCausalLaw (μ i) policy (P i))
    (hyp : I → H) (i₀ : H) (prior : I → ℝ)
    (τ : Ω → ℕ) (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n})
    (a : A) (ha : ∀ i, P i₀ a = P (hyp i) a)
    {E : Set Ω} (hEm : MeasurableSet E)
    (hE : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | tr.initialRunExit policy τ a ω = n}))
    (errTest costTest decisionTest : I → ℕ → ((n : ℕ) → CausalHistory R Y n) → ℝ≥0∞)
    (he : ∀ i n, Measurable (errTest i n)) (hc : ∀ i n, Measurable (costTest i n))
    (hd : ∀ i n, Measurable (decisionTest i n)) (β : I × H → ℝ)
    {M : ℕ} (hI : Fintype.card I ≤ M) (hH : Fintype.card H ≤ M)
    {ε B η δ L σmax πmin smin : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B) (hη : 0 < η)
    (hδ : 0 < δ) (hL : 0 < L) (hπ : 0 < πmin) (hs : 0 < smin)
    (hβ : ∀ j, 0 ≤ β j)
    (hac : ∀ i j b, P i b ≪ P j b)
    (hL2 : ∀ i j b, MemLp (llr (P i b) (P j b)) 2 (P i b))
    (hVar : ∀ i j b, variance (llr (P i b) (P j b)) (P i b) ≤ σmax^2)
    (hτI : ∀ i, Integrable (fun ω => (τ ω : ℝ)) (μ (hyp i)))
    (hDuration : ∀ i, (∫ ω, (τ ω : ℝ) ∂μ (hyp i)) ≤ B*L/(πmin*smin))
    (hErrBudget : ∀ i, (∫⁻ ω in E,
      errTest i (tr.initialRunExit policy τ a ω) (tr.trajectory ω) ∂μ (hyp i)) ≤ ENNReal.ofReal ε)
    (hCostBudget : (∑ i : I, ENNReal.ofReal (prior i) *
      ∫⁻ ω in E, costTest i (tr.initialRunExit policy τ a ω) (tr.trajectory ω) ∂μ (hyp i))
      ≤ ENNReal.ofReal B)
    (hDecisionBudget : ∀ j : I × H, (∫⁻ ω in E,
      decisionTest j.1 (tr.initialRunExit policy τ a ω) (tr.trajectory ω) ∂μ j.2)
      ≤ ENNReal.ofReal (β j)) :
    let σ := tr.initialRunExit policy τ a
    let err i ω := (tr.continuationExpectation policy (P (hyp i)) σ (errTest i) ω).toReal
    let cost ω := (∑ i : I, ENNReal.ofReal (prior i) *
      tr.continuationExpectation policy (P (hyp i)) σ (costTest i) ω).toReal
    let score (j : I × H) ω :=
      policy.logLikelihood (P (hyp j.1)) (P j.2) (σ ω) (tr.atTime (σ ω) ω)
    let weighted (j : I × H) ω := (ENNReal.ofReal (Real.exp (-score j ω)) *
      tr.continuationExpectation policy (P j.2) σ (decisionTest j.1) ω).toReal
    let fluct (j : I × H) ω := score j ω - (σ ω : ℝ) *
      (InformationTheory.klDiv (P (hyp j.1) a) (P j.2 a)).toReal
    (μ i₀).real (E \ macroscopicGoodHistories E err cost weighted fluct β ε B η δ L) ≤
      (M:ℝ)*Real.sqrt ε + η + (M:ℝ)^2*η + (M:ℝ)^2*σmax^2*B/(πmin*smin*δ^2*L) := by
  dsimp only
  let σ := tr.initialRunExit policy τ a
  have hσ := tr.measurable_initialRunExit policy τ a hτ
  let er (i : I) := tr.continuationExpectation policy (P (hyp i)) σ (errTest i)
  let cr (i : I) := tr.continuationExpectation policy (P (hyp i)) σ (costTest i)
  let score (j : I × H) ω :=
    policy.logLikelihood (P (hyp j.1)) (P j.2) (σ ω) (tr.atTime (σ ω) ω)
  let dr (j : I × H) ω := ENNReal.ofReal (Real.exp (-score j ω)) *
    tr.continuationExpectation policy (P j.2) σ (decisionTest j.1) ω
  let fluct (j : I × H) ω := score j ω - (σ ω : ℝ) *
    (InformationTheory.klDiv (P (hyp j.1) a) (P j.2 a)).toReal
  let cost ω : ℝ≥0∞ := ∑ i : I, ENNReal.ofReal (prior i) * cr i ω
  have hcR (i : I) : Measurable (cr i) :=
    tr.measurable_continuationExpectation policy _ σ hσ _ (hc i)
  have hDm (j : I × H) : Measurable (dr j) :=
    ((measurable_indexed _ hσ _ fun n =>
      (policy.measurable_logLikelihood (P (hyp j.1)) (P j.2) n).comp
        (tr.measurable_atTime n)).neg.exp.ennreal_ofReal).mul
      (tr.measurable_continuationExpectation policy _ σ hσ _ (hd j.1))
  have hCostM : Measurable cost :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hcR i)
  have hEr (i : I) := integral_toReal_of_budget
    (tr.measurable_continuationExpectation policy _ σ hσ _ (he i)) hε
    ((tr.initialRunExit_continuation_integral policy _ _ τ a (ha i)
      (hμ i₀) (hμ (hyp i)) hE _ (he i)).trans_le (hErrBudget i))
  have hDr (j : I × H) := integral_toReal_of_budget (hDm j) (hβ j)
    ((tr.initialRunExit_weighted_continuation_integral policy _ _ _ τ a (ha j.1)
      (hμ i₀) (hμ (hyp j.1)) (hμ j.2) (hac (hyp j.1) j.2)
      (hac j.2 (hyp j.1)) hE _ (hd j.1)).trans_le (hDecisionBudget j))
  have hCost := integral_toReal_of_budget (μ := μ i₀) (E := E) hCostM hB (by
    change (∫⁻ ω in E, ∑ i : I, ENNReal.ofReal (prior i) * cr i ω ∂μ i₀) ≤ _
    have hsum := lintegral_finsetSum (μ := (μ i₀).restrict E)
      (f := fun i ω => ENNReal.ofReal (prior i) * cr i ω) Finset.univ
      (fun i _ => measurable_const.mul (hcR i))
    rw [hsum]
    simp_rw [lintegral_const_mul _ (hcR _)]
    have hi (i : I) :=
      tr.initialRunExit_continuation_integral policy _ _ τ a (ha i)
        (hμ i₀) (hμ (hyp i)) hE _ (hc i)
    exact (Finset.sum_congr rfl fun i _ =>
      congrArg (ENNReal.ofReal (prior i) * ·) (hi i)).trans_le hCostBudget)
  have hFluct (j : I × H) : Integrable (fun ω => (fluct j ω)^2) (μ i₀) ∧
      (∫ ω, (fluct j ω)^2 ∂μ i₀) ≤ σmax^2*B*L/(πmin*smin) := by
    obtain ⟨_,hMem,hBound⟩ := tr.initialRunExit_llr_memLp policy _ _ (hμ (hyp j.1))
      (hac (hyp j.1) j.2) (hL2 (hyp j.1) j.2) (sq_nonneg σmax)
      (hVar (hyp j.1) j.2) τ hτ (hτI j.1) a
    have hTime : (∫ ω, (σ ω : ℝ) ∂μ (hyp j.1)) ≤ B*L/(πmin*smin) := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => Nat.cast_nonneg _) (hτI j.1) ?_).trans
        (hDuration j.1)
      exact ae_of_all _ fun ω => by
        change (σ ω : ℝ) ≤ (τ ω : ℝ)
        exact_mod_cast tr.initialRunExit_le_stop policy τ a ω
    let f (n : ℕ) (x : CausalHistory R Y n) :=
      (policy.logLikelihood (P (hyp j.1)) (P j.2) n x - (n : ℝ) *
        (InformationTheory.klDiv (P (hyp j.1) a) (P j.2 a)).toReal)^2
    have hf n : Measurable (f n) := ((policy.measurable_logLikelihood _ _ n).sub
      measurable_const).pow_const _
    obtain ⟨hIntegrable,hEq⟩ := tr.initialRunExit_setIntegral_nonneg_eq policy _ _ τ a
      (ha j.1) (hμ i₀) (hμ (hyp j.1)) hσ
      (E := Set.univ) (fun n => by simpa only [Set.univ_inter] using
        tr.measurableSet_initialRunExit_slice policy τ a hτ n)
      f hf (fun n x => sq_nonneg _) hMem.integrable_sq.integrableOn
    simp only [IntegrableOn, Measure.restrict_univ] at hIntegrable
    rw [Measure.restrict_univ, Measure.restrict_univ] at hEq
    refine ⟨hIntegrable, ?_⟩
    change (∫ ω, f (σ ω) (tr.atTime (σ ω) ω) ∂μ i₀) ≤ _
    rw [hEq]
    exact hBound.trans ((mul_le_mul_of_nonneg_left hTime (sq_nonneg σmax)).trans_eq (by ring))
  have hJ : Fintype.card (I × H) ≤ M^2 := by
    simpa only [Fintype.card_prod,pow_two] using Nat.mul_le_mul hI hH
  exact macroscopic_bad_history_bound_paper (μ i₀) hEm
    (fun i ω => (er i ω).toReal) (fun ω => (cost ω).toReal)
    (fun j ω => (dr j ω).toReal) fluct β
    hI hJ hε hB hη hδ hL hπ hs hβ (fun i => (hEr i).1)
    (fun _ => ae_of_all _ fun _ => ENNReal.toReal_nonneg) (fun i => (hEr i).2)
    hCost.1 (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hCost.2
    (fun j => (hDr j).1) (fun _ => ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (fun j => (hDr j).2) (fun j => (hFluct j).1) (fun j => (hFluct j).2)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
