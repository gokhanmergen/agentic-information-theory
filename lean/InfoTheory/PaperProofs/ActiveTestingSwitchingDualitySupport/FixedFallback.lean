module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackRestart
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.WeightedDeficit

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [Fintype A] [Nontrivial H] [Nonempty A]
  [DecidableEq H] [DecidableEq A] [MeasurableSpace H] [MeasurableSingletonClass H]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y)

/-- The manuscript's sampling-only Chernoff rate at the true hypothesis. -/
def fixedFallbackRate (i : H) : ℝ := by
  have : Nonempty {j : H // j ≠ i} := (exists_ne i).elim fun j hj => ⟨⟨j,hj⟩⟩
  exact sSup (chernoffRateSet (fun a (j : {j // j ≠ i}) => M.divergence a i j.val) M.sampling)

omit [DecidableEq A] [MeasurableSingletonClass A] in
theorem fixedFallbackRate_reciprocal (i : H) (x : A → ℝ)
    (hx : fixedFallbackFeasible M.divergence i x)
    (hmin : IsMinOn (sampleObjective M.sampling)
      {y | fixedFallbackFeasible M.divergence i y} x) :
    sampleObjective M.sampling x = 1/M.fixedFallbackRate i := by
  have : Nonempty {j : H // j ≠ i} := (exists_ne i).elim fun j hj => ⟨⟨j,hj⟩⟩
  let D a (j : {j // j ≠ i}) := M.divergence a i j.val
  obtain ⟨y,ν,hy,hν,hyMin,_,he⟩ :=
    dwell_strong_duality D M.sampling M.samplingPositive ⟨x,hx⟩
  have hObj : sampleObjective M.sampling y = sampleObjective M.sampling x :=
    le_antisymm (hyMin hx) (hmin hy)
  have hp : 0 < ∑ j, ν j := by
    rw [← he]
    by_contra! hCost
    have hy₀ (a : A) : y a = 0 := by
      have hle : M.sampling a*y a ≤ sampleObjective M.sampling y :=
        Finset.single_le_sum (fun b _ => mul_nonneg (M.samplingPositive b).le (hy.1 b))
          (Finset.mem_univ a)
      exact le_antisymm (nonpos_of_mul_nonpos_right (hle.trans hCost) (M.samplingPositive a)) (hy.1 a)
    let j : {j // j ≠ i} := Classical.choice inferInstance
    have hOne := hy.2 j
    norm_num [dose,hy₀] at hOne
  have hg := chernoff_rate_of_equal_dual_value D M.sampling M.samplingPositive hy hν he hp
  have hRate : M.fixedFallbackRate i = 1/∑ j,ν j := hg.csSup_eq
  rw [hRate, one_div_one_div, ← he, hObj]

/-- A simultaneous fixed-cost fresh continuation with a linear pathwise cap.
Under every true hypothesis its confidence-normalized expected cost converges
to the reciprocal Chernoff rate, uniformly in the previous action, restart
time, and realized pre-restart history. The same controller family is used
for all accuracy tolerances. -/
theorem exists_firstOrderFixedFallback (initial : H) (label : H → ℕ) :
    ∃ (trees : (a : A) → AdaptiveTree M.divergence a) (q : ℝ≥0∞) (B : ℝ),
      0 < q ∧ q < 1 ∧ 0 ≤ B ∧
      ∀ η > (0:ℝ), ∀ᶠ L : ℝ in atTop,
        ∀ (R : Type u) [MeasurableSpace R] (a : A) (priorPolicy : CausalPolicy R Y A)
          (n : ℕ) (x : CausalHistory R Y n) (i : H),
          let T := M.fixedFallbackPlan (trees a) q initial L
          let attached := M.attachFixedFallback (trees a) q initial label L priorPolicy n
          let restart := CausalTrace.restartTrace (R := R) (Y := Y) n
          let fresh := (T.controller M.law initial label).policy (Measure.dirac x)
          let stopped := (T.controller M.law initial label).stopped restart
          let μ := attached.trajectoryRestart (M.law i) n x
          let cost := M.normalizedCost restart fresh stopped a 1
          (μ.real {ω | stopped.report ω ≠ label i} ≤ Real.exp (-L)) ∧
          (∀ ω, cost ω ≤ B*L) ∧ Integrable cost μ ∧
          |(∫ ω, cost ω ∂μ)/L - 1/M.fixedFallbackRate i| < η := by
  classical
  obtain ⟨q₀,hq₀,hq₀l,hAff₀⟩ := M.exists_affinity_of_distinguishing
  let q := ENNReal.ofReal (Real.sqrt q₀.toReal)
  have hTop : q₀ ≠ ⊤ := (hq₀l.trans ENNReal.one_lt_top).ne
  have hqR : 0 < q₀.toReal := ENNReal.toReal_pos hq₀.ne' hTop
  have hq : 0 < q := ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 hqR)
  have hql : q < 1 := by
    apply ENNReal.ofReal_lt_one.mpr
    rw [← Real.sqrt_one]
    apply Real.sqrt_lt_sqrt hqR.le
    exact (ENNReal.toReal_lt_toReal hTop ENNReal.one_ne_top).mpr hq₀l |>.trans_le (by simp)
  have hsq : q^2 = q₀ := by
    unfold q
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hqR.le, ENNReal.ofReal_toReal hTop]
  have hAff (i j : H) (a : A) (ha : M.law i a ≠ M.law j a) :
      CausalPolicy.halfAffinity (M.law i) (M.law j) a ≤ q^2 := hsq ▸ hAff₀ i j a ha
  have hAff' (i j : H) (a : A) (ha : M.law i a ≠ M.law j a) :
      CausalPolicy.halfAffinity (M.law i) (M.law j) a ≤ q :=
    (hAff i j a ha).trans (calc
      q^2 = q*q := pow_two q
      _ ≤ q*1 := by gcongr
      _ = q := mul_one _)
  have hsep (i j : H) (hij : i ≠ j) : ∃ a, 0 < M.divergence a i j := by
    obtain ⟨a,ha⟩ := M.distinguishable i j hij
    exact ⟨a,(M.divergence_pos_iff a i j).mpr ha⟩
  obtain ⟨w,hw⟩ := exists_fixedFallback_minimizers M.divergence M.sampling M.divergence_nonneg
    M.samplingPositive hsep
  have hTree (a : A) := exists_fixedFallback_tree M.divergence a w (fun i => (hw i).1) hsep
  choose trees ht using hTree
  have hBench (a : A) (i : H) : M.plannedSampling (trees a) i = 1/M.fixedFallbackRate i :=
    (ht a i M.sampling).trans (M.fixedFallbackRate_reciprocal i (w i) (hw i).1 (hw i).2)
  choose b hb hbnd using (fun a : A => M.exists_fixedFallback_duration (trees a) hq hql initial)
  let sMax := ∑ a, M.sampling a
  let wMax := ∑ p : A×A, M.κ*M.transition p.1 p.2
  let B₀ := ∑ a, b a
  have hs (a : A) : M.sampling a ≤ sMax :=
    Finset.single_le_sum (fun c _ => (M.samplingPositive c).le) (Finset.mem_univ a)
  have hw' (a b : A) : M.κ*M.transition a b ≤ wMax :=
    Finset.single_le_sum (f := fun p : A × A => M.κ*M.transition p.1 p.2)
      (fun c _ => mul_nonneg M.κPositive.le (M.transition_nonneg _ _)) (Finset.mem_univ (a,b))
  have hC : 0 ≤ sMax+wMax := add_nonneg (Finset.sum_nonneg fun a _ => (M.samplingPositive a).le)
    (Finset.sum_nonneg fun c _ => mul_nonneg M.κPositive.le (M.transition_nonneg _ _))
  refine ⟨trees,q,B₀*(sMax+wMax),hq,hql,mul_nonneg (Finset.sum_nonneg fun a _ => hb a) hC,?_⟩
  intro η hη
  have hRel := eventually_all.mpr (fun a => M.eventually_fixedFallback_reliable (trees a) q initial
    label hq hql hAff')
  have hExp := eventually_all.mpr (fun a => M.eventually_fixedFallback_expected (trees a) q initial
    label hq hql hAff hη)
  filter_upwards [eventually_ge_atTop (1:ℝ),hRel,hExp] with L hL hRel hExp
  intro R _ a priorPolicy n x i
  let T := M.fixedFallbackPlan (trees a) q initial L
  let se : Measure (CausalHistory R Y n) := Measure.dirac x
  have : IsProbabilityMeasure se := by dsimp [se]; infer_instance
  let full := M.attachFixedFallback (trees a) q initial label L priorPolicy n
  let tr := CausalTrace.restartTrace (R := R) (Y := Y) n
  let u := (T.controller M.law initial label).policy se
  let d := (T.controller M.law initial label).stopped tr
  let μ j := full.trajectoryRestart (M.law j) n x
  let hProbability (j : H) : IsProbabilityMeasure (μ j) := by dsimp [μ]; infer_instance
  have hc j : tr.HasCausalLaw (μ j) u (M.law j) := by
    have hr := full.restartAt_hasCausalLaw (M.law j) n x
    rw [M.restartAt_attachFixedFallback (trees a) q initial label L priorPolicy n x] at hr
    exact hr
  obtain ⟨hInt,hErr⟩ := hExp a (CausalHistory R Y n) _ tr se i (μ i) (hc i)
  rw [hBench a i] at hErr
  refine ⟨hRel a (CausalHistory R Y n) _ tr se μ hc i, fun ω => ?_,hInt,hErr⟩
  have hh := M.normalizedCost_bound (trees a)
    ((trees a).tourCount q (fixedFallbackInflation L) L) (AdaptiveTree.tourFallback q L)
    initial (AdaptiveTree.tourThreshold (H := H) L) label tr se zero_lt_one hs hw' ω
  simp only [div_one] at hh
  have hB := Finset.single_le_sum (f := b) (fun a _ => hb a) (Finset.mem_univ a)
  change M.normalizedCost tr u d a 1 ω ≤ _
  refine hh.trans ?_
  change (T.durationBound initial:ℝ)*(sMax+wMax) ≤ _
  rw [mul_right_comm B₀]
  exact mul_le_mul_of_nonneg_right ((hbnd a L hL).1.trans
    (mul_le_mul_of_nonneg_right hB (zero_le_one.trans hL))) hC

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

open Lean in
run_cmd do
  for result in #[
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.TreeControllerPlan.replay_mapRestartSeed,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.attachFixedFallback_before,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.restartAt_attachFixedFallback,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.fixedFallbackRate_reciprocal,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.exists_firstOrderFixedFallback] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
