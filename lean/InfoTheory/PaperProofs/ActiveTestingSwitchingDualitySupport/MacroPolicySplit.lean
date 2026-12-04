module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.OperationalRestart

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {Ω A : Type*} {R Y : Type u}
  [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]

/-- A finite stopping time and a decision adapted to the sampled history. The
hypothesis labels are encoded by natural numbers. -/
structure StoppedPolicy (tr : CausalTrace Ω R Y) where
  time : Ω → ℕ
  report : Ω → ℕ
  time_slice : ∀ n, MeasurableSet[tr.historySigma n] {ω | time ω = n}
  report_slice : ∀ n i, MeasurableSet[tr.historySigma n] {ω | time ω = n ∧ report ω = i}

namespace StoppedPolicy

variable {tr : CausalTrace Ω R Y}

theorem measurable_time (d : StoppedPolicy tr) : Measurable d.time := by
  apply measurable_to_countable'
  intro n
  exact tr.historySigma_le n _ (d.time_slice n)

theorem measurable_report (d : StoppedPolicy tr) : Measurable d.report := by
  apply measurable_to_countable'
  intro i
  have h : d.report ⁻¹' {i} = ⋃ n, {ω | d.time ω = n ∧ d.report ω = i} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iUnion fun n => tr.historySigma_le n _ (d.report_slice n i)

/-- A realization of the terminal rule on all finite histories. -/
def announcedRule (d : StoppedPolicy tr) : CausalDecisionRule R Y :=
  (tr.exists_decisionRule d.time d.report d.time_slice d.report_slice).choose

theorem announce_eq (d : StoppedPolicy tr) (n : ℕ) (ω : Ω) :
    d.announcedRule.announce n (tr.atTime n ω) =
      if d.time ω = n then d.report ω + 1 else 0 :=
  (tr.exists_decisionRule d.time d.report d.time_slice d.report_slice).choose_spec n ω

end StoppedPolicy

namespace CausalTrace

/-- The first run ends in a transition if sampling continues beyond its exit. -/
def switching (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (τ : Ω → ℕ) (a : A) : Set Ω :=
  {ω | tr.initialRunExit policy τ a ω < τ ω}

/-- The action selected on the exit history (used on the switch branch). -/
def exitAction (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (τ : Ω → ℕ) (a : A) (ω : Ω) : A :=
  policy.next (tr.initialRunExit policy τ a ω) (tr.atTime (tr.initialRunExit policy τ a ω) ω)

variable [MeasurableSingletonClass A]

omit [MeasurableSingletonClass A] in
theorem exitAction_ne_of_switching (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (τ : Ω → ℕ) (a : A) {ω : Ω} (hω : ω ∈ tr.switching policy τ a) :
    tr.exitAction policy τ a ω ≠ a := by
  classical
  have he := Nat.find_spec (tr.exists_initialRunExit policy τ a ω)
  change tr.initialRunExit policy τ a ω = τ ω ∨ tr.exitAction policy τ a ω ≠ a at he
  exact he.resolve_left (show tr.initialRunExit policy τ a ω < τ ω from hω).ne

theorem measurableSet_switching_slice (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (d : StoppedPolicy tr) (a : A) (n : ℕ) :
    MeasurableSet[tr.historySigma n]
      (tr.switching policy d.time a ∩ {ω | tr.initialRunExit policy d.time a ω = n}) := by
  have hσ := tr.measurableSet_initialRunExit_slice policy d.time a d.time_slice n
  have he :
      tr.switching policy d.time a ∩ {ω | tr.initialRunExit policy d.time a ω = n} =
        {ω | d.time ω = n}ᶜ ∩ {ω | tr.initialRunExit policy d.time a ω = n} := by
    ext ω
    have hle := tr.initialRunExit_le_stop policy d.time a ω
    simp only [switching, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
    omega
  rw [he]
  exact (d.time_slice n).compl.inter hσ

theorem measurableSet_switching (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (d : StoppedPolicy tr) (a : A) :
    MeasurableSet (tr.switching policy d.time a) :=
  measurableSet_lt (tr.measurable_initialRunExit policy d.time a d.time_slice) d.measurable_time

theorem measurableSet_stopReport_slice (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (d : StoppedPolicy tr) (a : A) (n i : ℕ) :
    MeasurableSet[tr.historySigma n]
      ((tr.switching policy d.time a)ᶜ ∩ {ω | d.report ω = i} ∩
        {ω | tr.initialRunExit policy d.time a ω = n}) := by
  have hσ := tr.measurableSet_initialRunExit_slice policy d.time a d.time_slice n
  have he :
      (tr.switching policy d.time a)ᶜ ∩ {ω | d.report ω = i} ∩
        {ω | tr.initialRunExit policy d.time a ω = n} =
        {ω | d.time ω = n ∧ d.report ω = i} ∩ {ω | tr.initialRunExit policy d.time a ω = n} := by
    ext ω
    have hle := tr.initialRunExit_le_stop policy d.time a ω
    simp only [switching, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
    omega
  rw [he]
  exact (d.report_slice n i).inter hσ

theorem measurableSet_stop_slice (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (d : StoppedPolicy tr) (a : A) (n : ℕ) :
    MeasurableSet[tr.historySigma n]
      ((tr.switching policy d.time a)ᶜ ∩ {ω | tr.initialRunExit policy d.time a ω = n}) := by
  have hσ := tr.measurableSet_initialRunExit_slice policy d.time a d.time_slice n
  have he :
      (tr.switching policy d.time a)ᶜ ∩ {ω | tr.initialRunExit policy d.time a ω = n} =
        {ω | d.time ω = n} ∩ {ω | tr.initialRunExit policy d.time a ω = n} := by
    ext ω
    have hle := tr.initialRunExit_le_stop policy d.time a ω
    simp only [switching, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
    omega
  rw [he]
  exact (d.time_slice n).inter hσ

/-- For a fixed earlier prefix, the transfer policy is again an adapted
stopping policy on the terminating trajectories. -/
def StoppedPolicyRestart {n : ℕ} (r : CausalDecisionRule R Y) :
    StoppedPolicy ((restartTrace n).restrictPaths ((r.restartAt n).terminates (restartTrace n))) where
  time := (r.restartAt n).terminalTime (restartTrace n)
  report := (r.restartAt n).terminalDecision (restartTrace n)
  time_slice := (r.restartAt n).measurableSet_terminal_time (restartTrace n)
  report_slice := (r.restartAt n).measurableSet_terminal_outcome (restartTrace n)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- Nonnegative sampling and transition prices make every finite action cost nonnegative. -/
theorem actionCost_nonneg (s : A → ℝ) (w : A → A → ℝ) (a : A) (act : ℕ → A) (n : ℕ)
    (hs : ∀ b, 0 ≤ s b) (hw : ∀ b c, 0 ≤ w b c) :
    0 ≤ actionCost s w a act n :=
  Finset.sum_nonneg fun _ _ => add_nonneg (hs _) (hw _ _)

omit [MeasurableSingletonClass A] in
theorem measurable_policyCost (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (s : A → ℝ) (w : A → A → ℝ) (a : A) (τ : Ω → ℕ) (ht : Measurable τ)
    (hs : Measurable s) (hw : Measurable (Function.uncurry w)) :
    Measurable (tr.policyCost policy s w a τ) := by
  let act (n : ℕ) := policy.next n ∘ tr.atTime n
  have ha n : Measurable (act n) := (policy.next_measurable n).comp (tr.measurable_atTime n)
  refine measurable_indexed τ ht (fun n ω => actionCost s w a (fun k => act k ω) n) ?_
  intro k
  apply Finset.measurable_sum
  intro n _
  have hpre : Measurable (fun ω => if n = 0 then a else act (n-1) ω) := by
    by_cases h : n = 0 <;> simp [h, ha, measurable_const]
  exact (hs.comp (ha n)).add (hw.comp (hpre.prodMk (ha n)))


/-- Physical cost through the first run, including its leaving
transition when the terminal rule still calls for an observation. -/
def firstRunCharge (policy : CausalPolicy R Y A) (r : CausalDecisionRule R Y)
    (s : A → ℝ) (w : A → A → ℝ) (a : A) (n : ℕ) (x : CausalHistory R Y n) : ℝ :=
  (n : ℝ) * s a + if r.announce n x = 0 then w a (policy.next n x) else 0

omit [MeasurableSingletonClass A] in
theorem measurable_firstRunCharge (policy : CausalPolicy R Y A) (r : CausalDecisionRule R Y)
    (s : A → ℝ) (w : A → A → ℝ) (a : A)
    (hw : Measurable (Function.uncurry w)) (n : ℕ) :
    Measurable (firstRunCharge policy r s w a n) :=
  measurable_const.add (((hw.comp (measurable_const.prodMk (policy.next_measurable n)))).ite
    ((r.measurable_announce n) (measurableSet_singleton 0))
    measurable_const)

omit [MeasurableSingletonClass A] in
theorem firstRunCharge_nonneg (policy : CausalPolicy R Y A) (r : CausalDecisionRule R Y)
    (s : A → ℝ) (w : A → A → ℝ) (a : A) (n : ℕ) (x : CausalHistory R Y n)
    (hs : ∀ b, 0 ≤ s b) (hw : ∀ b c, 0 ≤ w b c) :
    0 ≤ firstRunCharge policy r s w a n x := by
  unfold firstRunCharge
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hs _)) (by split <;> simp [hw])

omit [MeasurableSingletonClass A] in
theorem policyCost_eq_firstRunCharge_add_tail (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (d : StoppedPolicy tr)
    (s : A → ℝ) (w : A → A → ℝ) (hdiag : ∀ b, w b b = 0) (a : A) (ω : Ω) :
    let σ := tr.initialRunExit policy d.time a ω
    tr.policyCost policy s w a d.time ω =
      firstRunCharge policy d.announcedRule s w a σ (tr.atTime σ ω) +
        d.announcedRule.trajectoryTailCost policy s w σ (tr.trajectory ω) := by
  dsimp only
  let n := tr.initialRunExit policy d.time a ω
  have hle : n ≤ d.time ω := tr.initialRunExit_le_stop policy d.time a ω
  have hc := tr.policyCost_initialRunExit policy s w hdiag a d.time ω
  dsimp only at hc
  rw [d.announcedRule.trajectoryTailCost_of_realized tr policy d.time d.report d.announce_eq
    s w _ ω hle, hc, firstRunCharge, d.announce_eq]
  change (n : ℝ) * s a +
      (if n < d.time ω then w a (policy.next n (tr.atTime n ω)) +
        actionCost s w (policy.next n (tr.atTime n ω))
          (fun j => policy.next (n+j) (tr.atTime (n+j) ω)) (d.time ω-n) else 0) =
    (n : ℝ) * s a +
      (if (if d.time ω = n then d.report ω+1 else 0) = 0 then
        w a (policy.next n (tr.atTime n ω)) else 0) +
      actionCost s w (policy.next n (tr.atTime n ω))
        (fun j => policy.next (n+j) (tr.atTime (n+j) ω)) (d.time ω-n)
  rcases hle.lt_or_eq with h | h
  · rw [ite_eq_left h, ite_eq_right h.ne', ite_eq_left rfl, add_assoc]
  · simp [h, actionCost]

/-- One normalized term of the original Bayesian cost becomes the prefix
charge and expected tail under the common stopped-prefix law. This
identity uses extended nonnegative integrals and so holds before either
expectation is known to be finite. -/
theorem normalizedPolicyCost_lintegral_eq_common_prefix
    [Countable A] (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (P₀ P : Kernel A Y) [IsMarkovKernel P₀] [IsMarkovKernel P]
    {μ₀ μ : Measure Ω} [IsFiniteMeasure μ]
    (h₀ : tr.HasCausalLaw μ₀ policy P₀) (h : tr.HasCausalLaw μ policy P)
    (d : StoppedPolicy tr) (a : A) (ha : P₀ a = P a)
    (s : A → ℝ) (w : A → A → ℝ) (hs : Measurable s)
    (hw : Measurable (Function.uncurry w)) (hs₀ : ∀ b, 0 ≤ s b)
    (hw₀ : ∀ b c, 0 ≤ w b c) (hdiag : ∀ b, w b b = 0) {L : ℝ} (hL : 0 < L) :
    let σ := tr.initialRunExit policy d.time a
    let pref (n : ℕ) (x : CausalHistory R Y n) :=
      ENNReal.ofReal (firstRunCharge policy d.announcedRule s w a n x / L)
    let tail n y :=
      ENNReal.ofReal (d.announcedRule.trajectoryTailCost policy s w n y / L)
    (∫⁻ ω, ENNReal.ofReal (tr.policyCost policy s w a d.time ω / L) ∂μ) =
      (∫⁻ ω, pref (σ ω) (tr.atTime (σ ω) ω) ∂μ₀) +
        ∫⁻ ω, tr.continuationExpectation policy P σ tail ω ∂μ₀ := by
  dsimp only
  let σ := tr.initialRunExit policy d.time a
  let pref (n : ℕ) (x : CausalHistory R Y n) :=
    ENNReal.ofReal (firstRunCharge policy d.announcedRule s w a n x / L)
  let tail n y :=
    ENNReal.ofReal (d.announcedRule.trajectoryTailCost policy s w n y / L)
  have hσ := tr.measurable_initialRunExit policy d.time a d.time_slice
  have hE n : MeasurableSet[tr.historySigma n] (Set.univ ∩ {ω | σ ω = n}) := by
    simpa only [Set.univ_inter] using tr.measurableSet_initialRunExit_slice policy d.time a d.time_slice n
  have hp n : Measurable (pref n) :=
    ((measurable_firstRunCharge policy d.announcedRule s w a hw n).div_const _).ennreal_ofReal
  have ht n : Measurable (tail n) :=
    ((d.announcedRule.measurable_trajectoryTailCost policy s w hs hw n).div_const _).ennreal_ofReal
  have hp' : Measurable (fun ω => pref (σ ω) (tr.atTime (σ ω) ω)) :=
    measurable_indexed σ hσ _ fun n => (hp n).comp (tr.measurable_atTime n)
  have hEq (ω : Ω) :
      ENNReal.ofReal (tr.policyCost policy s w a d.time ω / L) =
        pref (σ ω) (tr.atTime (σ ω) ω) + tail (σ ω) (tr.trajectory ω) := by
    have ht₀ : 0 ≤ d.announcedRule.trajectoryTailCost policy s w (σ ω) (tr.trajectory ω) := by
      rw [d.announcedRule.trajectoryTailCost_of_realized tr policy d.time d.report d.announce_eq
        s w _ ω (tr.initialRunExit_le_stop policy d.time a ω)]
      exact actionCost_nonneg s w _ _ _ hs₀ hw₀
    rw [tr.policyCost_eq_firstRunCharge_add_tail policy d s w hdiag a, add_div,
      ENNReal.ofReal_add (div_nonneg (firstRunCharge_nonneg policy d.announcedRule
        s w a _ _ hs₀ hw₀) hL.le) (div_nonneg ht₀ hL.le)]
  have hprefix := tr.initialRunExit_setLIntegral_eq policy P₀ P d.time a ha h₀ h hE pref hp
  have htail := tr.initialRunExit_continuation_integral policy P₀ P d.time a ha h₀ h hE tail ht
  simp only [Measure.restrict_univ] at hprefix htail
  simp_rw [hEq]
  rw [lintegral_add_left hp', ← hprefix, ← htail]

end CausalTrace

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
