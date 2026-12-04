module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupExpectation
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupExpectationSpending
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {Ω H : Type*} {R Y A : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace H] [Fintype A] [MeasurableSingletonClass A] [Countable H] [DecidableEq A]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

omit [MeasurableSingletonClass A] in
theorem cleanupEntry_le_exit (ω : Ω) :
    T.cleanupEntry tr gain hGain ω ≤ T.cleanupExit tr gain hGain ω :=
  (CausalTrace.firstTrigger_spec _ _ _ _ ω).1

omit [MeasurableSingletonClass A] in
theorem cleanupExit_slice (n : ℕ) :
    MeasurableSet[tr.historySigma n] {ω | T.cleanupExit tr gain hGain ω = n} := by
  unfold cleanupExit
  apply tr.measurableSet_firstTrigger_slice _ _ _ _ (T.cleanupEntry_slice tr gain hGain)
    ((T.controller gain hGain).stopped tr).time_slice
  intro a
  have he : {ω | ¬ ∃ s, (T.observedState tr gain hGain a ω).1 = .coreCleanup s} =
      (⋃ s : ℕ, {ω | (T.observedState tr gain hGain a ω).1 = .coreCleanup s})ᶜ := by
    ext ω
    simp
  rw [he]
  exact (@MeasurableSet.iUnion Ω _ (tr.historySigma a) _ _ fun s =>
    (T.observedState_mode_measurable tr gain hGain a) (measurableSet_singleton (.coreCleanup s))).compl

omit [MeasurableSingletonClass A] in
theorem measurable_cleanupEntry : Measurable (T.cleanupEntry tr gain hGain) :=
  measurable_to_countable' fun n => tr.historySigma_le n _ (T.cleanupEntry_slice tr gain hGain n)

theorem measurable_cleanupExit : Measurable (T.cleanupExit tr gain hGain) :=
  measurable_to_countable' fun n => tr.historySigma_le n _ (T.cleanupExit_slice tr gain hGain n)

/-- A sample in the core cleanup interval is chosen predictably. -/
theorem cleanup_interval_predictable (n : ℕ) :
    MeasurableSet[tr.historySigma n]
      {ω | T.cleanupEntry tr gain hGain ω ≤ n ∧ n < T.cleanupExit tr gain hGain ω} := by
  have he := tr.measurableSet_time_le_of_slices (T.cleanupEntry_slice tr gain hGain) n
  have hf := (tr.measurableSet_time_le_of_slices (T.cleanupExit_slice tr gain hGain) n).compl
  simpa only [← Set.ofPred_and, Set.compl_ofPred, not_le] using he.inter hf

omit [MeasurableSpace H] [MeasurableSingletonClass A] [Countable H] in
private theorem measurable_coordinate_at_time (c : A) (n : ℕ) :
    Measurable (T.observedCoordinate tr gain hGain c n) := by
  have hProj : Measurable (fun s : State H A => s.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact ((T.coordinate_measurable c).comp
    (hProj.comp ((T.controller gain hGain).measurable_replay n))).comp (tr.measurable_atTime n)

private theorem measurable_coordinate_at_clock (c : A) {e : Ω → ℕ} (he : Measurable e) :
    Measurable (fun ω => T.observedCoordinate tr gain hGain c (e ω) ω) :=
  (measurable_from_prod_countable_left
    (f := fun wn : Ω × ℕ => T.observedCoordinate tr gain hGain c wn.2 wn.1)
    (T.measurable_coordinate_at_time tr gain hGain c)).comp (measurable_id.prodMk he)

/-- The actual number of samples taken in cyclic core cleanup before the
controller leaves it or the global sample cap is reached. -/
def cleanupDuration (ω : Ω) : ℕ :=
  T.cleanupExit tr gain hGain ω - T.cleanupEntry tr gain hGain ω

theorem measurable_cleanupDuration : Measurable (T.cleanupDuration tr gain hGain) :=
  (T.measurable_cleanupExit tr gain hGain).sub (T.measurable_cleanupEntry tr gain hGain)

theorem cleanupEntry_add_duration (ω : Ω) :
    T.cleanupEntry tr gain hGain ω+T.cleanupDuration tr gain hGain ω =
      T.cleanupExit tr gain hGain ω :=
  Nat.add_sub_of_le (T.cleanupEntry_le_exit tr gain hGain ω)

/-- The sum of absolute coordinates at the cleanup entry clock. -/
def cleanupEntryMagnitude (ω : Ω) : ℝ :=
  ∑ c ∈ T.core.toFinset,
    |T.observedCoordinate tr gain hGain c (T.cleanupEntry tr gain hGain ω) ω|

theorem measurable_cleanupEntryMagnitude : Measurable (T.cleanupEntryMagnitude tr gain hGain) :=
  Finset.measurable_sum _ fun c _ =>
    continuous_abs.measurable.comp
      (T.measurable_coordinate_at_clock tr gain hGain c (T.measurable_cleanupEntry tr gain hGain))

/-- The conditional full-sweep tail gives an expected duration bound for the
actual stopped cyclic cleanup, including sample caps inside a sweep. The
entry budget need only dominate the coordinates on paths entering cleanup. -/
theorem cleanup_process_expected_duration_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Kernel A Y} [IsMarkovKernel P] (seed : Measure R) [IsProbabilityMeasure seed]
    (hLaw : tr.HasCausalLaw μ ((T.controller gain hGain).policy seed) P)
    (a₀ : A) (reference : Ω)
    (hCore : 0 < T.core.length) (hUnique : T.core.Nodup)
    {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    (hBudget : ∀ ω, 0 < T.cleanupDuration tr gain hGain ω → ∀ c ∈ T.core,
      T.observedCoordinate tr gain hGain c (T.cleanupEntry tr gain hGain ω) ω ≤ X ω)
    (inc : A → A → Y → ℝ)
    (hAffine : ∀ score a y c, T.coordinate (fun j => score j+gain a j y) c =
      T.coordinate score c+inc a c y)
    (mean : A → A → ℝ) (hMean : ∀ a ∈ T.core, ∀ c ∈ T.core,
      mean a c = -(if a=c then 1 else 0))
    (hMeas : ∀ c ∈ T.core, Measurable (Function.uncurry (fun a y => inc a c y-mean a c)))
    (t K : ℝ) (ht : 0 < t) (hK : 0 ≤ K)
    (hpos : ∀ c ∈ T.core, ∀ a, (∫⁻ y, ENNReal.ofReal (Real.exp (t*(inc a c y-mean a c))) ∂P a) ≤
      ENNReal.ofReal (Real.exp (K*t^2)))
    (hneg : ∀ c ∈ T.core, ∀ a, (∫⁻ y, ENNReal.ofReal (Real.exp (-t*(inc a c y-mean a c))) ∂P a) ≤
      ENNReal.ofReal (Real.exp (K*t^2))) :
    let q := ENNReal.ofReal (Real.exp (-t/2+K*t^2*(T.core.length:ℝ)))
    let B := ENNReal.ofReal (2*(T.core.toFinset.card:ℝ))
    (∫⁻ ω, (T.cleanupDuration tr gain hGain ω : ℝ≥0∞) ∂μ) ≤
      (T.core.length:ℝ≥0∞)*(1 + 2*(∫⁻ ω, ENNReal.ofReal (X ω) ∂μ) + B*q*(1-q)⁻¹) := by
  dsimp only
  let q := ENNReal.ofReal (Real.exp (-t/2+K*t^2*(T.core.length:ℝ)))
  let B := ENNReal.ofReal (2*(T.core.toFinset.card:ℝ))
  apply cleanup_expected_duration_le μ hCore (T.measurable_cleanupDuration tr gain hGain) hX hX₀ B q
  intro n
  let E := T.cleanupEntryBelow tr gain hGain (((n+1:ℕ):ℝ)/2)
  have hsub : {ω | T.core.length*(n+1) < T.cleanupDuration tr gain hGain ω ∧
        X ω ≤ (((n+1:ℕ):ℝ)/2)} ⊆
      E ∩ {ω | T.cleanupEntry tr gain hGain ω+T.core.length*(n+1) < T.cleanupExit tr gain hGain ω} := by
    intro ω h
    obtain ⟨hD,hXn⟩ := h
    have hdpos : 0 < T.cleanupDuration tr gain hGain ω := (Nat.zero_le _).trans_lt hD
    have htime := T.cleanupEntry_add_duration tr gain hGain ω
    have he : T.cleanupEntry tr gain hGain ω < T.cleanupExit tr gain hGain ω := by omega
    have htime' := (Nat.add_lt_add_left hD (T.cleanupEntry tr gain hGain ω)).trans_eq htime
    refine ⟨⟨he.trans_le (T.cleanupExit_le_stop tr gain hGain ω), ?_⟩, htime'⟩
    exact fun c hc => (hBudget ω hdpos c hc).trans hXn
  have h := T.cleanup_survival_tail tr gain hGain seed hLaw a₀ reference (n+1) (Nat.succ_pos n)
    hCore hUnique inc hAffine mean hMean hMeas t K ht hK hpos hneg
  dsimp only at h
  have hExp : ENNReal.ofReal (2*(T.core.toFinset.card:ℝ)*Real.exp
        (-t*(((n+1:ℕ):ℝ)/2)+(K*t^2)*(T.core.length:ℝ)*(n+1:ℕ))) = B*q^(n+1) := by
    dsimp only [B,q]
    have hArg : -t*(((n+1:ℕ):ℝ)/2)+(K*t^2)*(T.core.length:ℝ)*(n+1:ℕ) =
        ((n+1:ℕ):ℝ)*(-t/2+K*t^2*(T.core.length:ℝ)) := by
      push_cast
      ring
    rw [hArg, Real.exp_nat_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (Real.exp_nonneg _)]
  rw [hExp] at h
  exact (measure_mono hsub).trans (h.trans (mul_le_of_le_one_right' prob_le_one))

/-- A coordinate's terminal magnitude after cyclic cleanup is bounded in
expectation by its entry magnitude plus the mean stopped duration times
the uniform first absolute moment of its increments. -/
theorem cleanup_process_terminal_coordinate_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Kernel A Y} [IsMarkovKernel P] (seed : Measure R) [IsProbabilityMeasure seed]
    (hLaw : tr.HasCausalLaw μ ((T.controller gain hGain).policy seed) P)
    (c : A) (inc : A → A → Y → ℝ)
    (hAffine : ∀ score a y c, T.coordinate (fun j => score j+gain a j y) c =
      T.coordinate score c+inc a c y)
    (hMeas : Measurable (Function.uncurry (fun a y => inc a c y)))
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hMom : ∀ a, (∫⁻ y, ‖inc a c y‖ₑ ∂P a) ≤ B) :
    (∫⁻ ω, ‖T.observedCoordinate tr gain hGain c (T.cleanupExit tr gain hGain ω) ω‖ₑ ∂μ) ≤
      (∫⁻ ω, ‖T.observedCoordinate tr gain hGain c (T.cleanupEntry tr gain hGain ω) ω‖ₑ ∂μ) +
      B*(∫⁻ ω, (T.cleanupDuration tr gain hGain ω : ℝ≥0∞) ∂μ) := by
  refine tr.stopped_interval_terminal_magnitude_le ((T.controller gain hGain).policy seed) P hLaw
    hMeas hB hMom (T.cleanup_interval_predictable tr gain hGain)
    (T.measurable_coordinate_at_clock tr gain hGain c (T.measurable_cleanupEntry tr gain hGain)) ?_
  intro ω
  rw [Finset.sum_Ico_eq_sum_range]
  nth_rw 1 [← T.cleanupEntry_add_duration tr gain hGain ω]
  simpa only [cleanupDuration,add_comm] using
    T.observedCoordinate_eq_reward_sum tr gain hGain seed (T.cleanupEntry tr gain hGain ω)
      (T.cleanupDuration tr gain hGain ω) ω c inc hAffine

omit [MeasurableSpace H] [MeasurableSingletonClass A] [Countable H] in
theorem cleanupEntryMagnitude_nonneg (ω : Ω) :
    0 ≤ T.cleanupEntryMagnitude tr gain hGain ω :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [MeasurableSpace H] [MeasurableSingletonClass A] [Countable H] in
theorem cleanup_entry_coordinate_le_magnitude (ω : Ω) {c : A} (hc : c ∈ T.core) :
    T.observedCoordinate tr gain hGain c (T.cleanupEntry tr gain hGain ω) ω ≤
      T.cleanupEntryMagnitude tr gain hGain ω := by
  refine (le_abs_self _).trans ?_
  unfold cleanupEntryMagnitude
  exact Finset.single_le_sum
    (f := fun a => |T.observedCoordinate tr gain hGain a (T.cleanupEntry tr gain hGain ω) ω|)
    (fun _ _ => abs_nonneg _) (List.mem_toFinset.mpr hc)

/-- The aggregate core-coordinate overshoot at the end of actual cyclic
cleanup is at most the entry magnitude plus the core dimension times the
uniform absolute increment moment times the expected cleanup duration. -/
theorem cleanup_process_terminal_core_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Kernel A Y} [IsMarkovKernel P] (seed : Measure R) [IsProbabilityMeasure seed]
    (hLaw : tr.HasCausalLaw μ ((T.controller gain hGain).policy seed) P)
    (inc : A → A → Y → ℝ)
    (hAffine : ∀ score a y c, T.coordinate (fun j => score j+gain a j y) c =
      T.coordinate score c+inc a c y)
    (hMeas : ∀ c ∈ T.core, Measurable (Function.uncurry (fun a y => inc a c y)))
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hMom : ∀ c ∈ T.core, ∀ a, (∫⁻ y, ‖inc a c y‖ₑ ∂P a) ≤ B) :
    (∫⁻ ω, ∑ c ∈ T.core.toFinset,
      ‖T.observedCoordinate tr gain hGain c (T.cleanupExit tr gain hGain ω) ω‖ₑ ∂μ) ≤
      (∫⁻ ω, ENNReal.ofReal (T.cleanupEntryMagnitude tr gain hGain ω) ∂μ) +
      (T.core.toFinset.card:ℝ≥0∞)*B*(∫⁻ ω, (T.cleanupDuration tr gain hGain ω : ℝ≥0∞) ∂μ) := by
  let x (c : A) (ω : Ω) := ‖T.observedCoordinate tr gain hGain c (T.cleanupEntry tr gain hGain ω) ω‖ₑ
  let y (c : A) (ω : Ω) := ‖T.observedCoordinate tr gain hGain c (T.cleanupExit tr gain hGain ω) ω‖ₑ
  let C := ∫⁻ ω, (T.cleanupDuration tr gain hGain ω : ℝ≥0∞) ∂μ
  have hx (c : A) : Measurable (x c) :=
    (T.measurable_coordinate_at_clock tr gain hGain c (T.measurable_cleanupEntry tr gain hGain)).eNorm
  have hy (c : A) : Measurable (y c) :=
    (T.measurable_coordinate_at_clock tr gain hGain c (T.measurable_cleanupExit tr gain hGain)).eNorm
  have he (ω : Ω) : (∑ c ∈ T.core.toFinset, x c ω) =
      ENNReal.ofReal (T.cleanupEntryMagnitude tr gain hGain ω) := by
    simp only [x, cleanupEntryMagnitude, ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
      Real.eNorm_eq_ofReal_abs]
  change (∫⁻ ω, ∑ c ∈ T.core.toFinset, y c ω ∂μ) ≤ _
  calc
    _ = ∑ c ∈ T.core.toFinset, ∫⁻ ω, y c ω ∂μ := lintegral_finsetSum _ fun c _ => hy c
    _ ≤ ∑ c ∈ T.core.toFinset, ((∫⁻ ω, x c ω ∂μ) + B*C) := by
      apply Finset.sum_le_sum
      intro c hc
      have hc' := List.mem_toFinset.mp hc
      exact T.cleanup_process_terminal_coordinate_le tr gain hGain seed hLaw c inc hAffine
        (hMeas c hc') hB (hMom c hc')
    _ = _ := by
      rw [Finset.sum_add_distrib, ← lintegral_finsetSum _ (fun c _ => hx c)]
      simp only [he, Finset.sum_const, nsmul_eq_mul, mul_assoc, C]


end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

open Lean Elab Command

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.cleanupExit_slice,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.cleanup_interval_predictable,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.measurable_cleanupDuration,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.measurable_cleanupEntryMagnitude,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.cleanupEntryMagnitude_nonneg,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.cleanup_entry_coordinate_le_magnitude,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.cleanup_process_expected_duration_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.cleanup_process_terminal_coordinate_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.cleanup_process_terminal_core_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
