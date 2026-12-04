module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentAcyclicPrice
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentSwitchBill
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedOperationalAsymptotics

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Nontrivial H]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

private theorem acyclic_switch_bill (start : B.support) (a₀ : A)
    (order : List B.support) (q : ℝ≥0∞) :
    ∃ W ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
      let st := fixedAcyclicStages (order.map Subtype.val)
      ∫ ω, B.launchPrefixSwitching start st q L a₀ ω ∂B.launchPrefixLaw start st q L i ≤ W := by
  let st := fixedAcyclicStages (order.map Subtype.val)
  let W := ∑ a : A, ∑ b : A, M.price 1 a b
  have hW : 0 ≤ W := Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => M.price_nonneg zero_le_one a b
  have hPrice (a b : A) : M.price 1 a b ≤ W := calc
    _ ≤ ∑ c : A, M.price 1 a c :=
      Finset.single_le_sum (f := fun c => M.price 1 a c)
        (fun c _ => M.price_nonneg zero_le_one a c) (Finset.mem_univ b)
    _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ b : A, M.price 1 a b)
      (fun a _ => Finset.sum_nonneg fun b _ => M.price_nonneg zero_le_one a b) (Finset.mem_univ a)
  refine ⟨((B.support.card:ℝ)+order.length+5)*W,by positivity,Filter.Eventually.of_forall ?_⟩
  intro L
  have h := B.launchPrefix_expected_switching_bound start st q L a₀ (fun _ => rfl) W hW hPrice
  have hClock (ω : LaunchOutcomes Y) :
      B.launchCleanupExit start st q L ω = B.launchCleanupEntry start st q L ω :=
    B.launchCleanupExit_eq_entry_of_noCore start st q L rfl rfl ω
  have hDuration : (fun ω : LaunchOutcomes Y => (B.launchCleanupDuration start st q L ω:ℝ)) =
      fun _ => 0 := by
    funext ω
    simp [launchCleanupDuration,hClock]
  have hStage : (B.fixedPrefixLaunch start st q L).billStageBudget (M.price 1) = 0 := by
    simp [FixedPrefixPlan.billStageBudget,fixedPrefixLaunch,st,fixedAcyclicStages]
  simp only [hStage,hDuration,integral_zero,mul_zero,zero_add,add_zero] at h
  simpa [st,fixedAcyclicStages] using h

/-- Theorem 2(a). Acyclic transverse noise gives bounded optimum
excess, and the explicit probe, topological cleanup and fresh
fallback yield one reliable family with the matching first-order
limit under every hypothesis. The result uses the original fixed
physical prices for an arbitrary macroscopic scale field. -/
theorem fixedAcyclic_operational_theorem (hCoreEmpty : B.core = ∅)
    (hExp : ∀ (a : A) (j : Rival i),
      0 ∈ interior (integrableExpSet (B.deploymentGain a j) (M.law i a)))
    (start : B.support) (a₀ : A) (label : H → ℕ) (hLabel : Function.Injective label) :
    (M.fixedExcess a₀ label i B.rate =O[𝓝[>] (0:ℝ)] (fun _ => (1:ℝ))) ∧
      ∃ (X : ℝ → M.OperationalTest) (C : ℝ), 0 ≤ C ∧
      (∀ α > 0, (X α).reliable label α ∧ ∀ j, (X α).integrableFixedCost M a₀ j) ∧
      (∀ᶠ α : ℝ in 𝓝[>] (0:ℝ), (X α).reliable label α ∧
        (∀ j, (X α).integrableFixedCost M a₀ j) ∧
        (X α).fixedTransitionCost M a₀ i ≤ Real.log (1/α)/B.rate+C) ∧
      (∀ j : H, Tendsto (fun α : ℝ => (X α).fixedTransitionCost M a₀ j/Real.log (1/α))
        (𝓝[>] (0:ℝ)) (𝓝 (1/M.fixedFallbackRate j))) ∧
      (∀ᶠ α : ℝ in 𝓝[>] (0:ℝ),
        -(4/B.rate) ≤ M.fixedExcess a₀ label i B.rate α ∧ M.fixedExcess a₀ label i B.rate α ≤ C) := by
  obtain ⟨X,C,hC,hFam,hFirst⟩ := B.exists_fixedAcyclic_physical_family_of_switch_bound
    hCoreEmpty hExp start a₀ label hLabel (fun order _ q _ _ =>
      B.fixedPriceBasis.acyclic_switch_bill start a₀ order q)
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 hFam
  let Y (α : ℝ) := X (max L₀ (Real.log (1/α)))
  have hL : Tendsto (fun α : ℝ => Real.log (1/α)) (𝓝[>] (0:ℝ)) atTop := by
    have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    simpa only [Function.comp_def,one_div,Real.log_inv] using h
  have hEq (α : ℝ) (hα : 0 < α) : Real.exp (-Real.log (1/α)) = α := by
    rw [Real.exp_neg,Real.exp_log (one_div_pos.mpr hα),one_div,inv_inv]
  have hReliable (α : ℝ) (hα : 0 < α) :
      (Y α).reliable label α ∧ ∀ j, (Y α).integrableFixedCost M a₀ j := by
    obtain ⟨hRel,hInt,_⟩ := hL₀ _ (le_max_left _ _)
    refine ⟨fun j => (hRel j).trans ?_,hInt⟩
    calc
      Real.exp (-max L₀ (Real.log (1/α))) ≤ Real.exp (-Real.log (1/α)) :=
        Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
      _ = α := hEq α hα
  have hExcess := B.fixedExcess_bounded_of_operational_family a₀ label hLabel X C
    (hFam.mono fun L h => ⟨h.1,h.2.1 i,h.2.2⟩)
  have hClip := hL.eventually (eventually_ge_atTop L₀)
  refine ⟨?_,Y,C,hC,hReliable,?_,?_,hExcess⟩
  · apply Asymptotics.IsBigO.of_bound (max (4/B.rate) C)
    filter_upwards [hExcess] with α h
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_one,mul_one]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans h.1,h.2.trans (le_max_right _ _)⟩
  · filter_upwards [hClip,self_mem_nhdsWithin] with α hClip hα
    change 0 < α at hα
    have hUpper := (hL₀ _ hClip).2.2
    have hY : Y α = X (Real.log (1/α)) := by simp only [Y,max_eq_right hClip]
    exact ⟨(hReliable α hα).1,(hReliable α hα).2,hY.symm ▸ hUpper⟩
  · intro j
    refine ((hFirst j).comp hL).congr' ?_
    filter_upwards [hClip] with α hClip
    simp only [Function.comp_apply,Y,max_eq_right hClip]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

run_cmd do
  let result := ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.fixedAcyclic_operational_theorem
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
