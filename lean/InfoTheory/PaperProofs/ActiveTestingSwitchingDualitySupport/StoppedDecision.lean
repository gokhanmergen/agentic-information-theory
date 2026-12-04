module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.RestartPolicy
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseAProbability
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

open MeasureTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {Ω : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y]

/-- A measurable announcement on each observed history. Code zero
means continue, and code i+1 means stop and report hypothesis i. -/
structure CausalDecisionRule (R Y : Type u) [MeasurableSpace R] [MeasurableSpace Y] where
  announce : (n : ℕ) → CausalHistory R Y n → ℕ
  measurable_announce : ∀ n, Measurable (announce n)

namespace CausalTrace

/-- An integer stopping time and a decision measurable at the stop can
be represented by a common measurable announcement rule on histories. -/
theorem exists_decisionRule (tr : CausalTrace Ω R Y) (τ decide : Ω → ℕ)
    (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n})
    (hd : ∀ n i, MeasurableSet[tr.historySigma n] {ω | τ ω = n ∧ decide ω = i}) :
    ∃ rule : CausalDecisionRule R Y, ∀ n ω,
      rule.announce n (tr.atTime n ω) = if τ ω = n then decide ω+1 else 0 := by
  classical
  let code (n : ℕ) (ω : Ω) := if τ ω = n then decide ω+1 else 0
  have hCode (n : ℕ) : Measurable[tr.historySigma n] (code n) := by
    let : MeasurableSpace Ω := tr.historySigma n
    apply measurable_to_countable'
    intro i
    cases i with
    | zero =>
      have he : code n ⁻¹' {0} = {ω | τ ω = n}ᶜ := by
        ext ω
        by_cases h : τ ω = n <;> simp [code,h]
      rw [he]
      exact (hτ n).compl
    | succ i =>
      have he : code n ⁻¹' {i+1} = {ω | τ ω = n ∧ decide ω = i} := by
        ext ω
        by_cases h : τ ω = n <;> simp [code,h]
      rw [he]
      exact hd n i
  have hex (n : ℕ) := (hCode n).exists_eq_measurable_comp
  choose announce hm ha using hex
  refine ⟨⟨announce,hm⟩, fun n ω => ?_⟩
  exact (congrFun (ha n) ω).symm

/-- Reconstructing the tail of an actual coherent trajectory gives the
same extended history at each subsequent time. -/
theorem restartTrace_atTime_trajectory (tr : CausalTrace Ω R Y) (n : ℕ) :
    ∀ k ω, CausalHistory.extendEquiv n k ((restartTrace n).atTime k (tr.trajectory ω)) =
      tr.atTime (n+k) ω
  | 0, _ => rfl
  | k+1, ω => by
      change (CausalHistory.extendEquiv n k
        ((restartTrace n).atTime (k+1) (tr.trajectory ω)).1,
        (tr.atTime (n+k+1) ω).2) = tr.atTime (n+k+1) ω
      rw [(restartTrace n).coherent k, restartTrace_atTime_trajectory tr n k ω, ← tr.coherent]
      rfl

end CausalTrace

namespace CausalDecisionRule

/-- Start reading announcements at the fixed prefix length. The entire
retained history remains available to the decision rule. -/
def restartAt (rule : CausalDecisionRule R Y) (n : ℕ) :
    CausalDecisionRule (CausalHistory R Y n) Y where
  announce k y := rule.announce (n+k) (CausalHistory.extendEquiv n k y)
  measurable_announce k :=
    (rule.measurable_announce (n+k)).comp (CausalHistory.extendEquiv n k).measurable

/-- Along the true trajectory a restarted rule gives the original decision
at the remaining stopping time, and keeps sampling at every earlier time. -/
theorem restartAt_announce_of_realized (rule : CausalDecisionRule R Y)
    (tr : CausalTrace Ω R Y) (τ decide : Ω → ℕ)
    (hAnn : ∀ n ω, rule.announce n (tr.atTime n ω) = if τ ω = n then decide ω+1 else 0)
    (n k : ℕ) (ω : Ω) (hn : n ≤ τ ω) :
    (rule.restartAt n).announce k ((CausalTrace.restartTrace n).atTime k (tr.trajectory ω)) =
      if τ ω-n = k then decide ω+1 else 0 := by
  change rule.announce (n+k)
      (CausalHistory.extendEquiv n k ((CausalTrace.restartTrace n).atTime k (tr.trajectory ω))) = _
  rw [tr.restartTrace_atTime_trajectory, hAnn]
  have he : τ ω = n+k ↔ τ ω-n = k := by omega
  simp [he]

/-- The first nonzero announcement at a given time and with a given
hypothesis label, as an observable event. -/
def decisionAt (rule : CausalDecisionRule R Y) (tr : CausalTrace Ω R Y) (n i : ℕ) :
    Set Ω :=
  {ω | rule.announce n (tr.atTime n ω) = i+1} ∩
    ⋂ k : Fin n, {ω | rule.announce k (tr.atTime k ω) = 0}

theorem measurableSet_decisionAt (rule : CausalDecisionRule R Y)
    (tr : CausalTrace Ω R Y) (n i : ℕ) :
    MeasurableSet[tr.historySigma n] (rule.decisionAt tr n i) := by
  have hAnn k : Measurable[tr.historySigma k] (fun ω => rule.announce k (tr.atTime k ω)) :=
    (rule.measurable_announce k).comp (comap_measurable (tr.atTime k))
  have hStage (k : Fin n) :
      MeasurableSet[tr.historySigma n] {ω | rule.announce k (tr.atTime k ω) = 0} :=
    tr.historyFiltration.mono k.isLt.le _ (hAnn k (measurableSet_singleton 0))
  exact @MeasurableSet.inter Ω (tr.historySigma n) _ _
    (hAnn n (measurableSet_singleton (i+1)))
    (@MeasurableSet.iInter Ω (Fin n) (tr.historySigma n) _ _ hStage)

/-- The announcement event agrees exactly with the original time and
decision on a realized trajectory. -/
theorem decisionAt_eq_of_realized (rule : CausalDecisionRule R Y)
    (tr : CausalTrace Ω R Y) (τ decide : Ω → ℕ)
    (hAnn : ∀ n ω, rule.announce n (tr.atTime n ω) = if τ ω = n then decide ω+1 else 0)
    (n i : ℕ) :
    rule.decisionAt tr n i = {ω | τ ω = n ∧ decide ω = i} := by
  ext ω
  simp only [decisionAt,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,hAnn]
  by_cases h : τ ω = n
  · have hne (k : Fin n) : n ≠ k := k.isLt.ne'
    simp [h,hne]
  · simp [h]

end CausalDecisionRule

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
