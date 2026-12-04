module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixProbe
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSplicePath

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {J A R Y : Type u} {Ω : Type*} [DecidableEq A] [Fintype A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace R]
  [MeasurableSpace Y] [MeasurableSpace Ω] (T : FixedPrefixPlan J A)
  (gain : A → J → Y → ℝ) (hg : ∀ a j, Measurable (gain a j))

local notation "c" => FixedPrefixPlan.controller T gain hg

/-- The terminal probe action moves directly to the mode determined by
the complete probe score. The same identity covers an empty probe. -/
theorem controller_mode_at_probeEnd :
    ∀ n (x : CausalHistory R Y n), n = T.probeActions.length →
      ((c).replay n x).1 = T.afterProbe ((c).replay n x).2.2.1 := by
  intro n x hn
  cases n with
  | zero =>
    have he : T.probeActions = [] := List.length_eq_zero_iff.mp hn.symm
    change T.initialMode = T.afterProbe (fun _ => 0)
    simp [initialMode,he]
  | succ n =>
    let old := (c).replay n x.1
    have hProbe : old.1 = .probe n :=
      T.controller_probe_mode gain hg n x.1 (by omega)
    change T.advanceMode old.1 old.2.2.2 (T.stepScore gain (old,x.2)) =
      T.afterProbe (T.stepScore gain (old,x.2))
    rw [hProbe]
    simp [advanceMode,← hn]

/-- Continuing beyond the deterministic probe schedule requires that
the complete probe passed. -/
theorem controller_probe_passes_of_stop_late (tr : CausalTrace Ω R Y) (ω : Ω)
    (h : T.probeActions.length < ((c).stopped tr).time ω) :
    T.probePasses (((c).replay T.probeActions.length
      (tr.atTime T.probeActions.length ω)).2.2.1) := by
  let n := T.probeActions.length
  let state := (c).replay n (tr.atTime n ω)
  have hMode := T.controller_mode_at_probeEnd gain hg n (tr.atTime n ω) rfl
  change state.1 = T.afterProbe state.2.2.1 at hMode
  have hWait := (c).announcement_before_stop tr ω n h
  change T.announcement state = 0 at hWait
  by_contra hFail
  have he : state.1 = .done false := by
    change ¬ T.probePasses state.2.2.1 at hFail
    simpa [afterProbe,hFail] using hMode
  by_cases hc : T.globalCap ≤ state.2.1 <;> simp [announcement,hc,he] at hWait

/-- The only prefix reports are acceptance of the target (decoded zero)
and entry to the fresh fallback (decoded one). -/
theorem controller_report_cases (tr : CausalTrace Ω R Y) (ω : Ω) :
    ((c).stopped tr).report ω = 0 ∨ ((c).stopped tr).report ω = 1 := by
  have hr : ∀ s : State J A, T.announcement s ≤ 2 := by
    intro s
    rcases s with ⟨mode,time,score,entry⟩
    by_cases hcap : T.globalCap ≤ time
    · simp [announcement,hcap]
    · cases mode with
      | probe n => simp [announcement,hcap]
      | stage k j n => simp [announcement,hcap]
      | coreCleanup n => simp [announcement,hcap]
      | noncoreCleanup as => simp [announcement,hcap]
      | done b => cases b <;> simp [announcement,hcap]
  let ctl : FiniteController R Y (State J A) A := (c)
  have hh : ctl.announcement (ctl.replay ((ctl.stopped tr).time ω)
      (tr.atTime ((ctl.stopped tr).time ω) ω)) ≤ 2 := hr _
  rw [ctl.announcement_at_stop tr ω] at hh
  change ((c).stopped tr).report ω+1 ≤ 2 at hh
  omega

variable (seed : Measure R) [IsProbabilityMeasure seed]

/-- A distinguishing action repeated in the deterministic complete
probe gives one affinity factor per occurrence. -/
theorem controller_probe_sign_pow (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a)
    (a : A) (m : ℕ) (hOcc : m ≤ T.probeActions.count a)
    (q : ℝ≥0∞) (hq : q ≤ 1) (hAff : CausalPolicy.halfAffinity P Q a ≤ q) :
    let p := (c).policy seed
    let n := T.probeActions.length
    p.historyLaw P n {x | p.logLikelihood P Q n x ≤ 0} ≤ q^m := by
  classical
  let p := (c).policy seed
  let act := listedSchedule T.initialAction T.probeActions
  let n := T.probeActions.length
  have hFollow : ∀ k ≤ n, ∀ x, x ∈ p.followedSchedule act k := by
    intro k
    induction k with
    | zero => exact fun _ _ => Set.mem_univ _
    | succ k ih =>
      intro hk x
      change (x.1,x.2) ∈ (p.followedSchedule act k ∩ p.next k ⁻¹' {act k}) ×ˢ (univ : Set Y)
      exact ⟨⟨ih (Nat.le_of_succ_le hk) x.1,
        T.controller_probe_action gain hg seed k x.1 (Nat.lt_of_succ_le hk)⟩,Set.mem_univ _⟩
  have hPow := p.historyLaw_scheduled_branch_error_le_pow P Q hPQ hQP act n a
    (measurableSet_le (p.measurable_logLikelihood P Q n) measurable_const)
    (fun x _ => hFollow n le_rfl x) (fun _ h => h)
  have hCount : m ≤ ((Finset.range n).filter fun k => act k = a).card := by
    change m ≤ ((Finset.range T.probeActions.length).filter
      fun k => listedSchedule T.initialAction T.probeActions k = a).card
    rw [listedSchedule_filter_card]
    exact hOcc
  refine hPow.trans ((pow_le_pow_left' hAff _).trans (pow_le_pow_right_of_le_one' hq ?_))
  convert hCount using 1
  congr 1
  ext k
  simp

/-- Under a rival, running the main prefix after its probe forces a
nonpositive rival-to-target score. The probability is bounded on the
actual causal law, using antisymmetry under that rival law. -/
theorem controller_rival_late_le (P : Kernel A Y) (Q : J → Kernel A Y)
    [IsMarkovKernel P] [∀ j, IsMarkovKernel (Q j)]
    (hPQ : ∀ j a, P a ≪ Q j a) (hQP : ∀ j a, Q j a ≪ P a)
    (hEq : ∀ a j y, gain a j y = CausalPolicy.actionLogRatio P (Q j) a y)
    (hPass : ∀ score, T.probePasses score → ∀ j, 0 < score j)
    (tr : CausalTrace Ω R Y) (j : J) {μ : Measure Ω}
    (hLaw : tr.HasCausalLaw μ ((c).policy seed) (Q j))
    (a : A) (m : ℕ) (hOcc : m ≤ T.probeActions.count a)
    (q : ℝ≥0∞) (hq : q ≤ 1) (hAff : CausalPolicy.halfAffinity (Q j) P a ≤ q) :
    μ {ω | T.probeActions.length < ((c).stopped tr).time ω} ≤ q^m := by
  let p := (c).policy seed
  let n := T.probeActions.length
  let E := {x | p.logLikelihood (Q j) P n x ≤ 0}
  have hm : MeasurableSet E :=
    measurableSet_le (p.measurable_logLikelihood (Q j) P n) measurable_const
  have hAnti := p.historyLaw_logLikelihood_antisymm (Q j) P (hQP j) (hPQ j) n
  rw [← hLaw.map_atTime n] at hAnti
  have hA := ae_of_ae_map (tr.measurable_atTime n).aemeasurable hAnti
  have hSub : ∀ᵐ ω ∂μ, n < ((c).stopped tr).time ω → tr.atTime n ω ∈ E := by
    filter_upwards [hA] with ω hh hω
    have h := hPass _ (T.controller_probe_passes_of_stop_late gain hg tr ω hω) j
    rw [T.controller_score_eq_logLikelihood P Q seed gain hg hEq j] at h
    change p.logLikelihood (Q j) P n (tr.atTime n ω) +
      p.logLikelihood P (Q j) n (tr.atTime n ω) = 0 at hh
    change p.logLikelihood P (Q j) n (tr.atTime n ω) > 0 at h
    change p.logLikelihood (Q j) P n (tr.atTime n ω) ≤ 0
    linarith
  have hSubset : μ {ω | T.probeActions.length < ((c).stopped tr).time ω} ≤ μ (tr.atTime n ⁻¹' E) :=
    measure_mono_ae hSub
  refine hSubset.trans ?_
  rw [← Measure.map_apply (tr.measurable_atTime n) hm,hLaw.map_atTime]
  exact T.controller_probe_sign_pow gain hg seed (Q j) P (hQP j) (hPQ j) a m hOcc q hq hAff

/-- The analogous probe rejection bound under the target is the union
of its nonpositive pairwise probe scores. -/
theorem controller_target_probe_reject_le [Fintype J]
    (P : Kernel A Y) (Q : J → Kernel A Y) [IsMarkovKernel P] [∀ j, IsMarkovKernel (Q j)]
    (hPQ : ∀ j a, P a ≪ Q j a) (hQP : ∀ j a, Q j a ≪ P a)
    (hEq : ∀ a j y, gain a j y = CausalPolicy.actionLogRatio P (Q j) a y)
    (hPass : ∀ score, T.probePasses score ↔ ∀ j, 0 < score j)
    (tr : CausalTrace Ω R Y) {μ : Measure Ω}
    (hLaw : tr.HasCausalLaw μ ((c).policy seed) P)
    (m : ℕ) (q : ℝ≥0∞) (hq : q ≤ 1)
    (hSep : ∀ j, ∃ a, m ≤ T.probeActions.count a ∧ CausalPolicy.halfAffinity P (Q j) a ≤ q) :
    μ {ω | ¬ T.probePasses (((c).replay T.probeActions.length
      (tr.atTime T.probeActions.length ω)).2.2.1)} ≤ (Fintype.card J:ℝ≥0∞)*q^m := by
  classical
  let p := (c).policy seed
  let n := T.probeActions.length
  let E (j : J) := {x | p.logLikelihood P (Q j) n x ≤ 0}
  let S (j : J) := tr.atTime n ⁻¹' E j
  have hSub : {ω | ¬ T.probePasses (((c).replay n (tr.atTime n ω)).2.2.1)} ⊆ ⋃ j, S j := by
    intro ω hω
    change ¬ T.probePasses _ at hω
    rw [hPass] at hω
    push Not at hω
    obtain ⟨j,hj⟩ := hω
    rw [T.controller_score_eq_logLikelihood P Q seed gain hg hEq j] at hj
    exact Set.mem_iUnion.mpr ⟨j,hj⟩
  refine (measure_mono hSub).trans ((measure_iUnion_le S).trans ?_)
  have hh (j : J) : μ (S j) ≤ q^m := by
    have hm : MeasurableSet (E j) :=
      measurableSet_le (p.measurable_logLikelihood P (Q j) n) measurable_const
    change μ (tr.atTime n ⁻¹' E j) ≤ q^m
    rw [← Measure.map_apply (tr.measurable_atTime n) hm,hLaw.map_atTime]
    obtain ⟨a,ha,hA⟩ := hSep j
    exact T.controller_probe_sign_pow gain hg seed P (Q j) (hPQ j) (hQP j) a m ha q hq hA
  exact (tsum_le_tsum hh).trans_eq (by simp [tsum_fintype,nsmul_eq_mul])

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
