module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixController
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TraversalVerification

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace FixedPrefixPlan

variable {H A : Type*} [DecidableEq A] [Countable A] (T : FixedPrefixPlan H A)

theorem nextNoncore_accepts (as : List A) (score : FixedPrefixScore H)
    (h : T.nextNoncore as score = .done true) : T.terminalPasses score := by
  classical
  induction as with
  | nil => simpa [nextNoncore] using h
  | cons a as ih =>
    by_cases he : T.coordinate score a ≤ 0
    · exact ih (by simpa [nextNoncore,he] using h)
    · simp [nextNoncore,he] at h

theorem enterCleanup_accepts (score : FixedPrefixScore H)
    (h : T.enterCleanup score = .done true) : T.terminalPasses score := by
  by_cases he : T.coreCleared score
  · exact T.nextNoncore_accepts _ _ (by simpa [enterCleanup,he] using h)
  · simp [enterCleanup,he] at h

theorem afterProbe_accepts (score : FixedPrefixScore H)
    (h : T.afterProbe score = .done true) : T.terminalPasses score := by
  classical
  by_cases hp : T.probePasses score
  · by_cases hStage : T.stages=0
    · exact T.enterCleanup_accepts score (by simpa [afterProbe,hp,hStage] using h)
    · by_cases hEntry : T.probeEntry score <;> simp [afterProbe,hp,hStage,hEntry] at h
  · simp [afterProbe,hp] at h

theorem stageAbort_accepts (k : ℕ) (score : FixedPrefixScore H)
    (h : T.stageAbort k score = .done true) : T.terminalPasses score := by
  cases hk : T.largeStage k
  · exact T.enterCleanup_accepts score (by simpa [stageAbort,hk] using h)
  · simp [stageAbort,hk] at h

theorem advanceMode_accepts (old : FixedPrefixMode A) (entry : A → ℝ) (score : FixedPrefixScore H)
    (hOpen : old ≠ .done true) (h : T.advanceMode old entry score = .done true) :
    T.terminalPasses score := by
  classical
  cases old with
  | probe n =>
    by_cases ht : n+1 < T.probeActions.length
    · simp [advanceMode,ht] at h
    · exact T.afterProbe_accepts score (by simpa [advanceMode,ht] using h)
  | stage k j n =>
    by_cases hDev : T.stageDeviation k j (n+1) entry score
    · exact T.stageAbort_accepts k score (by simpa [advanceMode,hDev] using h)
    · by_cases hTarget : T.coordinate score (T.stageAction k j) ≤ T.target k
      · by_cases hMore : j+1 < T.core.length
        · simp [advanceMode,hDev,hTarget,hMore] at h
        · by_cases hStage : k+1 < T.stages
          · simp [advanceMode,hDev,hTarget,hMore,hStage] at h
          · exact T.enterCleanup_accepts score (by simpa [advanceMode,hDev,hTarget,hMore,hStage] using h)
      · by_cases hCap : T.localCap k ≤ n+1
        · exact T.stageAbort_accepts k score (by simpa [advanceMode,hDev,hTarget,hCap] using h)
        · simp [advanceMode,hDev,hTarget,hCap] at h
  | coreCleanup n =>
    by_cases hClear : (n+1)%T.core.length=0 ∧ T.coreCleared score
    · exact T.nextNoncore_accepts _ _ (by simpa [advanceMode,hClear] using h)
    · simp [advanceMode,hClear] at h
  | noncoreCleanup as =>
    cases as with
    | nil => simpa [advanceMode] using h
    | cons a as =>
      by_cases ha : T.coordinate score a ≤ 0
      · exact T.nextNoncore_accepts _ _ (by simpa [advanceMode,ha] using h)
      · simp [advanceMode,ha] at h
  | done b => exact (hOpen h).elim

theorem announcement_accept_mode (s : State H A) (h : T.announcement s = 1) :
    s.1 = .done true := by
  by_cases hcap : T.globalCap ≤ s.2.1
  · simp [announcement,hcap] at h
  · rcases s with ⟨mode, time, score, entry⟩
    cases mode <;> simp [announcement,hcap] at h ⊢
    case done b => cases b <;> simp [announcement,hcap] at h ⊢

theorem announcement_zero_open (s : State H A) (h : T.announcement s = 0) :
    s.1 ≠ .done true := by
  intro he
  by_cases hcap : T.globalCap ≤ s.2.1
  · simp [announcement,hcap] at h
  · simp [announcement,hcap,he] at h

variable {R Y : Type u} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSingletonClass A]

theorem controller_score_eq_logLikelihood (P : Kernel A Y) (Q : H → Kernel A Y)
    [IsMarkovKernel P] [∀ j, IsMarkovKernel (Q j)] (seed : Measure R) [IsProbabilityMeasure seed]
    (gain : A → H → Y → ℝ) (hgain : ∀ a j, Measurable (gain a j))
    (hEq : ∀ a j y, gain a j y = CausalPolicy.actionLogRatio P (Q j) a y) (j : H) :
    ∀ n (x : CausalHistory R Y n),
      ((T.controller gain hgain).replay n x).2.2.1 j =
        ((T.controller gain hgain).policy seed).logLikelihood P (Q j) n x := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro x
    change ((T.controller gain hgain).replay n x.1).2.2.1 j +
      gain (T.phaseAction ((T.controller gain hgain).replay n x.1).1) j x.2 =
        ((T.controller gain hgain).policy seed).logLikelihood P (Q j) n x.1 +
          CausalPolicy.actionLogRatio P (Q j) (T.phaseAction ((T.controller gain hgain).replay n x.1).1) x.2
    rw [ih x.1,hEq]

theorem controller_accepts_at_terminal {Ω : Type*} [MeasurableSpace Ω]
    (gain : A → H → Y → ℝ) (hgain : ∀ a j, Measurable (gain a j))
    (tr : CausalTrace Ω R Y) (ω : Ω) (n : ℕ)
    (h : ω ∈ (T.controller gain hgain).rule.decisionAt tr n 0) :
    T.terminalPasses (((T.controller gain hgain).replay n (tr.atTime n ω)).2.2.1) := by
  let c := T.controller (R := R) gain hgain
  let state (k : ℕ) := c.replay k (tr.atTime k ω)
  have hMode : (state n).1 = .done true := T.announcement_accept_mode (state n) h.1
  cases n with
  | zero =>
    change T.initialMode = .done true at hMode
    change T.terminalPasses (fun _ => 0)
    by_cases ht : T.probeActions.isEmpty = true
    · exact T.afterProbe_accepts _ (by simpa [initialMode,ht] using hMode)
    · simp [initialMode,ht] at hMode
  | succ n =>
    have hOpen := T.announcement_zero_open (state n)
      (Set.mem_iInter.mp h.2 ⟨n,Nat.lt_succ_self _⟩)
    have he : state (n+1) = T.update gain (state n,(tr.atTime (n+1) ω).2) := by
      change T.update gain (c.replay n (tr.atTime (n+1) ω).1,(tr.atTime (n+1) ω).2) = _
      rw [tr.coherent]
    rw [he] at hMode
    change T.terminalPasses (state (n+1)).2.2.1
    rw [he]
    exact T.advanceMode_accepts _ _ _ hOpen hMode

open scoped ENNReal in
/-- The capped prefix alone has the paper's likelihood false-alarm guarantee
against every individual rival, without a union over the possible stop times. -/
theorem fixed_prefix_false_accept {Ω : Type*} [MeasurableSpace Ω]
    (P : Kernel A Y) (Q : H → Kernel A Y) [IsMarkovKernel P] [∀ j, IsMarkovKernel (Q j)]
    (hPQ : ∀ j a, P a ≪ Q j a) (hQP : ∀ j a, Q j a ≪ P a)
    (tr : CausalTrace Ω R Y) (seed : Measure R) [IsProbabilityMeasure seed]
    (gain : A → H → Y → ℝ) (hgain : ∀ a j, Measurable (gain a j))
    (hEq : ∀ a j y, gain a j y = CausalPolicy.actionLogRatio P (Q j) a y)
    (threshold : ℝ) (hThreshold : ∀ score, T.terminalPasses score → ∀ j, threshold ≤ score j)
    (μ : Measure Ω) (ν : H → Measure Ω) [IsProbabilityMeasure μ]
    (hμ : tr.HasCausalLaw μ ((T.controller gain hgain).policy seed) P)
    (hν : ∀ j, tr.HasCausalLaw (ν j) ((T.controller gain hgain).policy seed) (Q j))
    (j : H) :
    ν j {ω | ((T.controller gain hgain).stopped tr).report ω = 0} ≤
      ENNReal.ofReal (Real.exp (-threshold)) := by
  let p := (T.controller gain hgain).policy seed
  let d := (T.controller gain hgain).stopped tr
  refine tr.stopped_verification_error_le p P (Q j) (hPQ j) (hQP j) hμ (hν j)
    d.time {ω | d.report ω = 0} (fun n => ?_) threshold (fun ω hω => ?_)
  · have he : {ω | d.report ω = 0} ∩ {ω | d.time ω = n} =
        {ω | d.time ω = n ∧ d.report ω = 0} := by
      ext ω
      simp [and_comm]
    rw [he]
    exact d.report_slice n 0
  · have hd := ((T.controller gain hgain).stopped_outcome_iff tr ω (d.time ω) 0).mp ⟨rfl,hω⟩
    rw [← T.controller_score_eq_logLikelihood P Q seed gain hgain hEq j]
    exact hThreshold _ (T.controller_accepts_at_terminal gain hgain tr ω _ hd) j

end FixedPrefixPlan

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
