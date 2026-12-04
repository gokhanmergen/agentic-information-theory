module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.RestartTermination
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroPolicyCosts

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace Y] [MeasurableSpace A]

namespace CausalTrace

/-- Restrict the trace pointwise to a specified set of sample paths. -/
def restrictPaths (tr : CausalTrace Ω R Y) (E : Set Ω) : CausalTrace E R Y where
  atTime n x := tr.atTime n x.1
  measurable_atTime n := (tr.measurable_atTime n).comp measurable_subtype_coe
  coherent n x := tr.coherent n x.1

/-- Restricting to a full-measure set preserves the causal law on the
subtype, including all conditional observation kernels. -/
theorem HasCausalLaw.restrictPaths {tr : CausalTrace Ω R Y} {μ : Measure Ω}
    {policy : CausalPolicy R Y A} {P : Kernel A Y}
    (h : tr.HasCausalLaw μ policy P) {E : Set Ω}
    (hm : MeasurableSet E) (hFull : μ Eᶜ = 0) :
    (tr.restrictPaths E).HasCausalLaw (μ.comap Subtype.val) policy P := by
  have hmap : (μ.comap (Subtype.val : E → Ω)).map Subtype.val = μ := by
    rw [map_comap_subtype_coe hm, Measure.restrict_eq_self_of_ae_mem]
    exact ae_iff.mpr hFull
  have hTime n :
      (μ.comap (Subtype.val : E → Ω)).map ((tr.restrictPaths E).atTime n) =
        μ.map (tr.atTime n) := by
    change (μ.comap (Subtype.val : E → Ω)).map (tr.atTime n ∘ Subtype.val) = _
    rw [← Measure.map_map (tr.measurable_atTime n) measurable_subtype_coe, hmap]
  exact ⟨(hTime 0).trans h.seed_law, fun n => by rw [hTime, hTime, h.step_law]⟩

end CausalTrace

namespace CausalDecisionRule

theorem exists_announcement (rule : CausalDecisionRule R Y)
    (tr : CausalTrace Ω R Y) (x : rule.terminates tr) :
    ∃ n, rule.announce n (tr.atTime n x.1) ≠ 0 := by
  simpa only [terminates, Set.mem_iUnion, Set.mem_ofPred_eq] using x.2

/-- The first announcement time is finite on a terminating trajectory. -/
def terminalTime (rule : CausalDecisionRule R Y) (tr : CausalTrace Ω R Y)
    (x : rule.terminates tr) : ℕ := by
  classical
  exact Nat.find (rule.exists_announcement tr x)

/-- The first nonzero code, decoded as a hypothesis label. -/
def terminalDecision (rule : CausalDecisionRule R Y) (tr : CausalTrace Ω R Y)
    (x : rule.terminates tr) : ℕ :=
  rule.announce (rule.terminalTime tr x) (tr.atTime (rule.terminalTime tr x) x.1) - 1

/-- A time and label are the terminal outcome exactly when the
corresponding observable first-announcement event occurs. -/
theorem mem_decisionAt_iff_terminal (rule : CausalDecisionRule R Y)
    (tr : CausalTrace Ω R Y) (x : rule.terminates tr) (n i : ℕ) :
    x.1 ∈ rule.decisionAt tr n i ↔
      rule.terminalTime tr x = n ∧ rule.terminalDecision tr x = i := by
  classical
  simp only [decisionAt, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hn,hBefore⟩
    have hTime : rule.terminalTime tr x = n := by
      apply le_antisymm
      · exact Nat.find_min' (rule.exists_announcement tr x) (hn ▸ Nat.succ_ne_zero i)
      · by_contra! hlt
        exact Nat.find_spec (rule.exists_announcement tr x) (hBefore ⟨_,hlt⟩)
    refine ⟨hTime,?_⟩
    let label (k : ℕ) := rule.announce k (tr.atTime k x.1) - 1
    change label (rule.terminalTime tr x) = i
    rw [hTime]
    dsimp only [label]
    rw [hn, Nat.add_sub_cancel]
  · rintro ⟨rfl,hi⟩
    have hAnn := Nat.find_spec (rule.exists_announcement tr x)
    change rule.announce (rule.terminalTime tr x)
      (tr.atTime (rule.terminalTime tr x) x.1) ≠ 0 at hAnn
    refine ⟨?_,fun k => not_ne_iff.mp (Nat.find_min (rule.exists_announcement tr x) k.isLt)⟩
    unfold terminalDecision at hi
    omega

/-- The finite stopping decision on terminating paths is adapted to
the restricted trace. This holds on every point of the subtype. -/
theorem measurableSet_terminal_outcome (rule : CausalDecisionRule R Y)
    (tr : CausalTrace Ω R Y) (n i : ℕ) :
    MeasurableSet[(tr.restrictPaths (rule.terminates tr)).historySigma n]
      {x | rule.terminalTime tr x = n ∧ rule.terminalDecision tr x = i} := by
  have he :
      {x | rule.terminalTime tr x = n ∧ rule.terminalDecision tr x = i} =
        Subtype.val ⁻¹' rule.decisionAt tr n i := by
    ext x
    exact (rule.mem_decisionAt_iff_terminal tr x n i).symm
  rw [he]
  change MeasurableSet[(inferInstance : MeasurableSpace (CausalHistory R Y n)).comap
    (tr.atTime n ∘ Subtype.val)] _
  rw [← MeasurableSpace.comap_comp]
  exact (rule.measurableSet_decisionAt tr n i).preimage (comap_measurable Subtype.val)

/-- The restarted stopping time is a genuine stopping time on
the terminating trajectories. -/
theorem measurableSet_terminal_time (rule : CausalDecisionRule R Y)
    (tr : CausalTrace Ω R Y) (n : ℕ) :
    MeasurableSet[(tr.restrictPaths (rule.terminates tr)).historySigma n]
      {x | rule.terminalTime tr x = n} := by
  have he : {x | rule.terminalTime tr x = n} =
      ⋃ i : ℕ, {x | rule.terminalTime tr x = n ∧ rule.terminalDecision tr x = i} := by
    ext x
    simp
  rw [he]
  exact @MeasurableSet.iUnion (rule.terminates tr) ℕ _ _ _
    (rule.measurableSet_terminal_outcome tr n)


theorem measurable_terminalTime (rule : CausalDecisionRule R Y)
    (tr : CausalTrace Ω R Y) :
    Measurable (rule.terminalTime tr) := by
  apply measurable_to_countable'
  intro n
  exact (tr.restrictPaths (rule.terminates tr)).historySigma_le n _
    (rule.measurableSet_terminal_time tr n)

theorem measurable_terminalDecision (rule : CausalDecisionRule R Y)
    (tr : CausalTrace Ω R Y) :
    Measurable (rule.terminalDecision tr) := by
  apply measurable_to_countable'
  intro i
  have he : (rule.terminalDecision tr) ⁻¹' {i} =
      ⋃ n : ℕ, {x | rule.terminalTime tr x = n ∧ rule.terminalDecision tr x = i} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (tr.restrictPaths (rule.terminates tr)).historySigma_le n _
      (rule.measurableSet_terminal_outcome tr n i)

/-- The original stopped trajectory belongs to the terminating
subtype of any of its restarts before the stop. -/
theorem realized_restart_terminates (rule : CausalDecisionRule R Y)
    (tr : CausalTrace Ω R Y) (τ decide : Ω → ℕ)
    (hAnn : ∀ n ω, rule.announce n (tr.atTime n ω) = if τ ω = n then decide ω+1 else 0)
    (n : ℕ) (ω : Ω) (hn : n ≤ τ ω) :
    tr.trajectory ω ∈ (rule.restartAt n).terminates (CausalTrace.restartTrace n) := by
  apply Set.mem_iUnion.mpr
  refine ⟨τ ω-n,?_⟩
  change (rule.restartAt n).announce (τ ω-n)
    ((CausalTrace.restartTrace n).atTime (τ ω-n) (tr.trajectory ω)) ≠ 0
  rw [rule.restartAt_announce_of_realized tr τ decide hAnn _ _ _ hn, ite_eq_left rfl]
  exact Nat.succ_ne_zero _

/-- The stopped outcome on the terminating subtype recovers both
coordinates of the original residual outcome. -/
theorem terminal_outcome_restart_of_realized (rule : CausalDecisionRule R Y)
    (tr : CausalTrace Ω R Y) (τ decide : Ω → ℕ)
    (hAnn : ∀ n ω, rule.announce n (tr.atTime n ω) = if τ ω = n then decide ω+1 else 0)
    (n : ℕ) (ω : Ω) (hn : n ≤ τ ω) :
    let t := CausalTrace.restartTrace (R := R) (Y := Y) n
    let r := rule.restartAt n
    let x : r.terminates t := ⟨tr.trajectory ω, rule.realized_restart_terminates tr τ decide hAnn n ω hn⟩
    r.terminalTime t x = τ ω-n ∧ r.terminalDecision t x = decide ω := by
  dsimp only
  apply ((rule.restartAt n).mem_decisionAt_iff_terminal _ _ _ _).mp
  simp only [decisionAt, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rw [rule.restartAt_announce_of_realized tr τ decide hAnn _ _ _ hn, ite_eq_left rfl]
  · intro k
    rw [rule.restartAt_announce_of_realized tr τ decide hAnn _ _ _ hn,
      ite_eq_right k.isLt.ne']

/-- Under the fixed-prefix policy, both the starting action and
each subsequent action agree with the original action stream along
a realized path. Thus the cost charged after the first transition
is exactly the restarted policy cost. -/
theorem policyCost_restart_of_realized (rule : CausalDecisionRule R Y)
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (τ decide : Ω → ℕ)
    (hAnn : ∀ n ω, rule.announce n (tr.atTime n ω) = if τ ω = n then decide ω+1 else 0)
    (s : A → ℝ) (w : A → A → ℝ) (n : ℕ) (ω : Ω) (hn : n ≤ τ ω) :
    let t := CausalTrace.restartTrace (R := R) (Y := Y) n
    let r := rule.restartAt n
    let x : r.terminates t := ⟨tr.trajectory ω, rule.realized_restart_terminates tr τ decide hAnn n ω hn⟩
    let b := policy.next n (tr.atTime n ω)
    (t.restrictPaths (r.terminates t)).policyCost (policy.restartAt n (tr.atTime n ω))
        s w b (r.terminalTime t) x =
      actionCost s w b (fun j => policy.next (n+j) (tr.atTime (n+j) ω)) (τ ω-n) := by
  dsimp only
  unfold CausalTrace.policyCost
  rw [(rule.terminal_outcome_restart_of_realized tr τ decide hAnn n ω hn).1]
  congr 1
  funext k
  change policy.next (n+k)
    (CausalHistory.extendEquiv n k ((CausalTrace.restartTrace n).atTime k (tr.trajectory ω))) = _
  rw [tr.restartTrace_atTime_trajectory]


/-- The first announced label, recorded as an event on the whole
canonical trajectory space. A nonterminating path is in none of these events. -/
def trajectoryReports (rule : CausalDecisionRule R Y) (n i : ℕ) :
    Set ((k : ℕ) → CausalHistory R Y k) :=
  ⋃ k, (rule.restartAt n).decisionAt (CausalTrace.restartTrace n) k i

theorem measurableSet_trajectoryReports (rule : CausalDecisionRule R Y) (n i : ℕ) :
    MeasurableSet (rule.trajectoryReports n i) :=
  MeasurableSet.iUnion fun k => (CausalTrace.restartTrace n).historySigma_le k _
    ((rule.restartAt n).measurableSet_decisionAt (CausalTrace.restartTrace n) k i)

/-- The report event agrees with the genuine stopped decision on
the terminating subtype. -/
theorem mem_trajectoryReports_iff (rule : CausalDecisionRule R Y) (n i : ℕ)
    (y : (rule.restartAt n).terminates (CausalTrace.restartTrace n)) :
    y.1 ∈ rule.trajectoryReports n i ↔
      (rule.restartAt n).terminalDecision (CausalTrace.restartTrace n) y = i := by
  simp only [trajectoryReports, Set.mem_iUnion, CausalDecisionRule.mem_decisionAt_iff_terminal]
  exact ⟨fun ⟨_,_,hi⟩ => hi, fun hi => ⟨_,rfl,hi⟩⟩

/-- The whole-trajectory event and the genuine restarted terminal
decision have the same probability under the respective restart laws. -/
theorem trajectoryReports_measure_eq (rule : CausalDecisionRule R Y)
    (n i : ℕ) (ν : Measure ((k : ℕ) → CausalHistory R Y k))
    (hFull : ν ((rule.restartAt n).terminates (CausalTrace.restartTrace n))ᶜ = 0) :
    let r := rule.restartAt n
    let t := CausalTrace.restartTrace (R := R) (Y := Y) n
    ν (rule.trajectoryReports n i) =
      (ν.comap Subtype.val) {y : r.terminates t | r.terminalDecision t y = i} := by
  dsimp only
  let E := (rule.restartAt n).terminates (CausalTrace.restartTrace n)
  have hE : MeasurableSet E := (rule.restartAt n).measurableSet_terminates _
  have hmap : (ν.comap (Subtype.val : E → _)).map Subtype.val = ν := by
    rw [map_comap_subtype_coe hE, Measure.restrict_eq_self_of_ae_mem]
    exact ae_iff.mpr hFull
  conv_lhs => rw [← hmap, Measure.map_apply measurable_subtype_coe
    (rule.measurableSet_trajectoryReports n i)]
  congr 1
  ext y
  exact rule.mem_trajectoryReports_iff n i y

theorem mem_trajectoryReports_of_realized (rule : CausalDecisionRule R Y)
    (tr : CausalTrace Ω R Y) (τ decide : Ω → ℕ)
    (hAnn : ∀ n ω, rule.announce n (tr.atTime n ω) = if τ ω = n then decide ω+1 else 0)
    (n i : ℕ) (ω : Ω) (hn : n ≤ τ ω) :
    tr.trajectory ω ∈ rule.trajectoryReports n i ↔ decide ω = i := by
  let y : (rule.restartAt n).terminates (CausalTrace.restartTrace n) :=
    ⟨tr.trajectory ω, rule.realized_restart_terminates tr τ decide hAnn n ω hn⟩
  exact (rule.mem_trajectoryReports_iff n i y).trans
    (by rw [(rule.terminal_outcome_restart_of_realized tr τ decide hAnn n ω hn).2])

/-- The post-transition cost recorded on a restarted trajectory.
On the terminating subtype it is the stopped sum of the sampling
and transition costs. -/
def trajectoryTailCost (rule : CausalDecisionRule R Y) (policy : CausalPolicy R Y A)
    (s : A → ℝ) (w : A → A → ℝ) (n : ℕ) :
    ((k : ℕ) → CausalHistory R Y k) → ℝ :=
  let tr := CausalTrace.restartTrace (R := R) (Y := Y) n
  let r := rule.restartAt n
  Function.extend (Subtype.val : r.terminates tr → _) (fun y =>
    let action k := policy.next (n+k) (CausalHistory.extendEquiv n k (tr.atTime k y.1))
    actionCost s w (action 0) action (r.terminalTime tr y)) (fun _ => 0)

/-- The tail cost is a measurable integrand against the restart kernel. -/
theorem measurable_trajectoryTailCost (rule : CausalDecisionRule R Y)
    (policy : CausalPolicy R Y A) (s : A → ℝ) (w : A → A → ℝ)
    (hs : Measurable s) (hw : Measurable (Function.uncurry w)) (n : ℕ) :
    Measurable (rule.trajectoryTailCost policy s w n) := by
  let tr := CausalTrace.restartTrace (R := R) (Y := Y) n
  let r := rule.restartAt n
  let action (k : ℕ) (y : r.terminates tr) :=
    policy.next (n+k) (CausalHistory.extendEquiv n k (tr.atTime k y.1))
  have hm k : Measurable (action k) :=
    (policy.next_measurable (n+k)).comp ((CausalHistory.extendEquiv n k).measurable.comp
      ((tr.measurable_atTime k).comp measurable_subtype_coe))
  have hs' (m : ℕ) : Measurable (fun y => actionCost s w (action 0 y) (fun k => action k y) m) := by
    apply Finset.measurable_sum
    intro k _
    have hp : Measurable (fun y : r.terminates tr => if k = 0 then action 0 y else action (k-1) y) := by
      by_cases hk : k = 0 <;> simp [hk,hm]
    exact (hs.comp (hm k)).add (hw.comp (hp.prodMk (hm k)))
  have h := CausalTrace.measurable_indexed _ (r.measurable_terminalTime tr) _ hs'
  exact (MeasurableEmbedding.subtype_coe (r.measurableSet_terminates tr)).measurable_extend
    h measurable_const

/-- The measurable tail-cost integrand evaluates to the original
post-transition cost at every realized trajectory. -/
theorem trajectoryTailCost_of_realized (rule : CausalDecisionRule R Y)
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A) (τ decide : Ω → ℕ)
    (hAnn : ∀ n ω, rule.announce n (tr.atTime n ω) = if τ ω = n then decide ω+1 else 0)
    (s : A → ℝ) (w : A → A → ℝ) (n : ℕ) (ω : Ω) (hn : n ≤ τ ω) :
    rule.trajectoryTailCost policy s w n (tr.trajectory ω) =
      actionCost s w (policy.next n (tr.atTime n ω))
        (fun j => policy.next (n+j) (tr.atTime (n+j) ω)) (τ ω-n) := by
  let t := CausalTrace.restartTrace (R := R) (Y := Y) n
  let r := rule.restartAt n
  let x : r.terminates t :=
    ⟨tr.trajectory ω, rule.realized_restart_terminates tr τ decide hAnn n ω hn⟩
  change rule.trajectoryTailCost policy s w n x.1 = _
  unfold trajectoryTailCost
  rw [Subtype.coe_injective.extend_apply]
  change actionCost s w
    (policy.next n (CausalHistory.extendEquiv n 0 (t.atTime 0 x.1)))
    (fun j => policy.next (n+j) (CausalHistory.extendEquiv n j (t.atTime j x.1)))
    (r.terminalTime t x) = _
  rw [(rule.terminal_outcome_restart_of_realized tr τ decide hAnn n ω hn).1]
  have hpos (k : ℕ) : CausalHistory.extendEquiv n k (t.atTime k x.1) =
      tr.atTime (n+k) ω := tr.restartTrace_atTime_trajectory n k ω
  simp_rw [hpos]
  rfl


/-- Integrating the whole-trajectory tail cost gives the expected cost
of the genuine restarted policy on its terminating paths. Comparing the
first action with the fixed seed uses measurable singletons in the
action space. -/
theorem trajectoryTailCost_lintegral_eq_policyCost [MeasurableSingletonClass A]
    (rule : CausalDecisionRule R Y) (policy : CausalPolicy R Y A)
    (P : Kernel A Y) [IsMarkovKernel P] (n : ℕ) (x : CausalHistory R Y n)
    (s : A → ℝ) (w : A → A → ℝ) (hs : Measurable s)
    (hw : Measurable (Function.uncurry w))
    (hFull : (policy.trajectoryRestart P n x)
      ((rule.restartAt n).terminates (CausalTrace.restartTrace n))ᶜ = 0) :
    let t := CausalTrace.restartTrace (R := R) (Y := Y) n
    let r := rule.restartAt n
    let pol := policy.restartAt n x
    let ν := policy.trajectoryRestart P n x
    let E := r.terminates t
    (∫⁻ y, ENNReal.ofReal (rule.trajectoryTailCost policy s w n y) ∂ν) =
      ∫⁻ y, ENNReal.ofReal ((t.restrictPaths E).policyCost pol s w
        (policy.next n x) (r.terminalTime t) y) ∂ν.comap Subtype.val := by
  dsimp only
  let t := CausalTrace.restartTrace (R := R) (Y := Y) n
  let r := rule.restartAt n
  let pol := policy.restartAt n x
  let ν := policy.trajectoryRestart P n x
  let E := r.terminates t
  let ν' := ν.comap (Subtype.val : E → _)
  let b := policy.next n x
  have hE : MeasurableSet E := r.measurableSet_terminates t
  have hmap : ν'.map Subtype.val = ν := by
    rw [map_comap_subtype_coe hE, Measure.restrict_eq_self_of_ae_mem]
    exact ae_iff.mpr hFull
  have hLaw := (policy.restartAt_hasCausalLaw P n x).restrictPaths hE hFull
  let action (k : ℕ) (y : E) := pol.next k ((t.restrictPaths E).atTime k y)
  have hMap0 : ν'.map (action 0) = Measure.dirac b := by
    change ν'.map (pol.next 0 ∘ (t.restrictPaths E).atTime 0) = _
    rw [← Measure.map_map (pol.next_measurable 0) ((t.restrictPaths E).measurable_atTime 0),
      hLaw.seed_law]
    exact Measure.map_dirac' (pol.next_measurable 0) x
  have ha : ∀ᵐ y ∂ν', action 0 y = b := by
    rw [ae_iff]
    have hm : Measurable (action 0) := (pol.next_measurable 0).comp
      ((t.restrictPaths E).measurable_atTime 0)
    have h := congrArg (fun ν : Measure A => ν ({b}ᶜ)) hMap0
    rw [Measure.map_apply hm (measurableSet_singleton b).compl] at h
    simpa [Set.preimage_compl, Set.preimage] using h
  change (∫⁻ y, ENNReal.ofReal (rule.trajectoryTailCost policy s w n y) ∂ν) =
    ∫⁻ y, ENNReal.ofReal ((t.restrictPaths E).policyCost pol s w b (r.terminalTime t) y) ∂ν'
  conv_lhs => rw [← hmap, lintegral_map
    (rule.measurable_trajectoryTailCost policy s w hs hw n).ennreal_ofReal measurable_subtype_coe]
  apply lintegral_congr_ae
  filter_upwards [ha] with y hy
  change ENNReal.ofReal (rule.trajectoryTailCost policy s w n y.1) =
    ENNReal.ofReal (actionCost s w b (fun k => action k y) (r.terminalTime t y))
  unfold trajectoryTailCost
  rw [Subtype.coe_injective.extend_apply, ← hy]
  rfl

end CausalDecisionRule


namespace CausalTrace

/-- The expected realized residual cost on a stopped-prefix event
is exactly the integral of the corresponding fresh-law continuation
costs. The preceding switch is already charged by the prefix split. -/
theorem initialRunExit_tailCost_lintegral (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hLaw : tr.HasCausalLaw μ policy P)
    (τ decide : Ω → ℕ)
    (rule : CausalDecisionRule R Y)
    (hAnn : ∀ n ω, rule.announce n (tr.atTime n ω) = if τ ω = n then decide ω+1 else 0)
    (s : A → ℝ) (w : A → A → ℝ) (hs : Measurable s)
    (hw : Measurable (Function.uncurry w))
    (a : A) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[tr.historySigma n]
      (E ∩ {ω | tr.initialRunExit policy τ a ω = n})) :
    let σ := tr.initialRunExit policy τ a
    let act (ω : Ω) (n : ℕ) := policy.next n (tr.atTime n ω)
    (∫⁻ ω in E, ENNReal.ofReal
      (actionCost s w (act ω (σ ω)) (fun j => act ω (σ ω+j)) (τ ω-σ ω)) ∂μ) =
      ∫⁻ ω in E, tr.continuationExpectation policy P σ
        (fun n y => ENNReal.ofReal (rule.trajectoryTailCost policy s w n y)) ω ∂μ := by
  dsimp only
  have h := hLaw.setLIntegral_stopped_trajectory_restart _ E hE _
    (fun n => (rule.measurable_trajectoryTailCost policy s w hs hw n).ennreal_ofReal)
  simp_rw [rule.trajectoryTailCost_of_realized tr policy τ decide hAnn s w _ _
    (tr.initialRunExit_le_stop policy τ a _)] at h
  exact h

/-- A rival's actual decision probability on a stopped-prefix event
is the reference-prefix expectation of the restarted report
probabilities weighted by the stopped likelihood ratio. -/
theorem initialRunExit_weighted_report_probability [Countable A] [MeasurableSingletonClass A]
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    {μ ν : Measure Ω} [IsFiniteMeasure ν]
    (hμ : tr.HasCausalLaw μ policy P) (hν : tr.HasCausalLaw ν policy Q)
    (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a)
    (τ decide : Ω → ℕ)
    (rule : CausalDecisionRule R Y)
    (hAnn : ∀ n ω, rule.announce n (tr.atTime n ω) = if τ ω = n then decide ω+1 else 0)
    (a : A) (i : ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[tr.historySigma n]
      (E ∩ {ω | tr.initialRunExit policy τ a ω = n})) :
    let σ := tr.initialRunExit policy τ a
    (∫⁻ ω in E, {ω | decide ω = i}.indicator (fun _ => (1:ℝ≥0∞)) ω ∂ν) =
      ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q (σ ω) (tr.atTime (σ ω) ω))) *
        (policy.trajectoryRestart Q (σ ω) (tr.atTime (σ ω) ω))
          (rule.trajectoryReports (σ ω) i) ∂μ := by
  dsimp only
  let σ := tr.initialRunExit policy τ a
  let f n := (rule.trajectoryReports n i).indicator (fun _ => (1:ℝ≥0∞))
  have h := tr.stopped_trajectory_continuation_likelihood policy P Q hPQ hQP hμ hν σ E hE f
    (fun n => measurable_const.indicator (rule.measurableSet_trajectoryReports n i))
  have hreal (ω : Ω) : f (σ ω) (tr.trajectory ω) =
      {ω | decide ω = i}.indicator (fun _ => (1:ℝ≥0∞)) ω := by
    have he := rule.mem_trajectoryReports_of_realized tr τ decide hAnn (σ ω) i ω
      (tr.initialRunExit_le_stop policy τ a ω)
    change _ ↔ ω ∈ {ω | decide ω = i} at he
    dsimp only [f]
    by_cases hi : ω ∈ {ω | decide ω = i}
    · rw [Set.indicator_of_mem (he.mpr hi), Set.indicator_of_mem hi]
    · rw [Set.indicator_of_notMem (mt he.mp hi), Set.indicator_of_notMem hi]
  have hreport (ω : Ω) :
      (∫⁻ y, f (σ ω) y ∂policy.trajectoryRestart Q (σ ω) (tr.atTime (σ ω) ω)) =
      (policy.trajectoryRestart Q (σ ω) (tr.atTime (σ ω) ω)) (rule.trajectoryReports (σ ω) i) := by
    unfold f
    rw [lintegral_indicator (rule.measurableSet_trajectoryReports _ _), lintegral_one,
      Measure.restrict_apply_univ]
  simpa only [hreal,hreport] using h

/-- Almost every common prefix admits a simultaneous operational
restart for all hypotheses. The terminating subtype is the same for
all of them, and the shifted policy is causal under each restarted law. -/
theorem ae_initialRunExit_operational_restart {I : Type*} [Countable I]
    [Countable A] [MeasurableSingletonClass A]
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (P : I → Kernel A Y) [∀ i, IsMarkovKernel (P i)]
    (μ : I → Measure Ω) [∀ i, IsFiniteMeasure (μ i)]
    (hLaw : ∀ i, tr.HasCausalLaw (μ i) policy (P i))
    (hAC : ∀ i j a, P i a ≪ P j a) (ref : I)
    (τ decide : Ω → ℕ)
    (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n})
    (rule : CausalDecisionRule R Y)
    (hAnn : ∀ n ω, rule.announce n (tr.atTime n ω) = if τ ω = n then decide ω+1 else 0)
    (a : A) :
    let σ := tr.initialRunExit policy τ a
    ∀ᵐ ω ∂μ ref, ∀ i,
      let n := σ ω
      let x := tr.atTime n ω
      let t := restartTrace (R := R) (Y := Y) n
      let E := (rule.restartAt n).terminates t
      (t.restrictPaths E).HasCausalLaw
        ((policy.trajectoryRestart (P i) n x).comap Subtype.val)
        (policy.restartAt n x) (P i) := by
  dsimp only
  apply ae_all_iff.mpr
  intro i
  filter_upwards [tr.ae_initialRunExit_restart_terminates policy (P ref) (P i)
    (hLaw ref) (hLaw i) (hAC ref i) (hAC i ref) τ decide hτ rule hAnn a] with ω hω
  exact (policy.restartAt_hasCausalLaw _ _ _).restrictPaths
    ((rule.restartAt _).measurableSet_terminates (restartTrace _)) hω

end CausalTrace

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
