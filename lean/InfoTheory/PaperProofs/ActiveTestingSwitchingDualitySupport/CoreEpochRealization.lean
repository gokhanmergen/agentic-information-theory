module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CoreStoppedEpoch
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.EpochSwitchCost
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.WeightedDeficit

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {R Y A : Type u} {Ω : Type*}
    [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]

namespace CausalPolicy

/-- Canonical coordinate carried by a causal history. This definition
operates on the same nested histories used by the restart laws. -/
def coordinateHistory (policy : CausalPolicy R Y A) (inc : A → A → Y → ℝ)
    (initial : A → ℝ) : (n : ℕ) → CausalHistory R Y n → A → ℝ
  | 0, _, c => initial c
  | n+1, x, c => coordinateHistory policy inc initial n x.1 c + inc (policy.next n x.1) c x.2

theorem measurable_coordinateHistory (policy : CausalPolicy R Y A) (inc : A → A → Y → ℝ)
    (hInc : ∀ a c, Measurable (inc a c)) (initial : A → ℝ) (c : A) :
    ∀ n, Measurable (fun x => policy.coordinateHistory inc initial n x c)
  | 0 => measurable_const
  | n+1 => by
    have hr : Measurable (fun p : A × Y => inc p.1 c p.2) :=
      measurable_from_prod_countable_right fun a => hInc a c
    exact ((measurable_coordinateHistory policy inc hInc initial c n).comp measurable_fst).add
      (hr.comp (((policy.next_measurable n).comp measurable_fst).prodMk measurable_snd))

end CausalPolicy

namespace CausalTrace

variable (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)

def coordinateIncrement (inc : A → A → Y → ℝ) (c : A) (k : ℕ) (ω : Ω) : ℝ :=
  inc (tr.sampleAction policy k ω) c (tr.atTime (k+1) ω).2

theorem coordinateHistory_add (inc : A → A → Y → ℝ) (initial : A → ℝ)
    (ω : Ω) (n k : ℕ) (c : A) :
    policy.coordinateHistory inc initial (n+k) (tr.atTime (n+k) ω) c =
      policy.coordinateHistory inc initial n (tr.atTime n ω) c +
        ∑ j ∈ Finset.range k, tr.coordinateIncrement policy inc c (n+j) ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    change policy.coordinateHistory inc initial (n+k) (tr.atTime (n+k+1) ω).1 c +
      inc (policy.next (n+k) (tr.atTime (n+k+1) ω).1) c (tr.atTime (n+k+1) ω).2 = _
    rw [tr.coherent,ih,Finset.sum_range_succ,add_assoc]
    rfl

theorem tubeAction_restart_eq (n : ℕ) (x : CausalHistory R Y n) (k : ℕ) (ω : Ω) :
    (policy.restartAt n x).tubeAction ((restartTrace n).trajectory (tr.trajectory ω)) k =
      tr.sampleAction policy (n+k) ω := by
  change policy.next (n+k)
    (CausalHistory.extendEquiv n k ((restartTrace n).atTime k (tr.trajectory ω))) = _
  rw [tr.restartTrace_atTime_trajectory]
  rfl

theorem tubeReward_restart_eq (n : ℕ) (x : CausalHistory R Y n) (k : ℕ) (ω : Ω)
    (inc : A → A → Y → ℝ) (c : A) :
    (policy.restartAt n x).tubeReward inc c ((restartTrace n).trajectory (tr.trajectory ω)) k =
      tr.coordinateIncrement policy inc c (n+k) ω := by
  unfold CausalPolicy.tubeReward coordinateIncrement
  rw [tr.tubeAction_restart_eq policy]
  rfl

theorem stoppedTube_of_virtual_epoch (reference : Ω) (support core : Finset A)
    (inc : A → A → Y → ℝ) (initial : A → ℝ) (τ : Ω → ℕ)
    (e : ℕ) (ω : Ω) (d b : ℝ)
    (hLive : VirtualEpochs.clock core (tr.sampleAction policy) τ e ω < τ ω)
    (hPeeled : ∀ k, k < τ ω → tr.sampleAction policy k ω ∈ support →
      tr.sampleAction policy k ω ∉ core → ∀ c ∈ core, tr.coordinateIncrement policy inc c k ω = 0)
    (hEndpoint : ∀ c ∈ core, |policy.coordinateHistory inc initial
      (VirtualEpochs.clock core (tr.sampleAction policy) τ (e+1) ω)
      (tr.atTime (VirtualEpochs.clock core (tr.sampleAction policy) τ (e+1) ω) ω) c| ≤ d)
    (hOutside : ∀ c ∈ core,
      (∑ k ∈ Finset.range (τ ω), if tr.sampleAction policy k ω ∉ support then
        |tr.coordinateIncrement policy inc c k ω| else 0) ≤ b) :
    ω ∈ tr.coreStoppedTube policy reference support core inc
      (policy.coordinateHistory inc initial) (VirtualEpochs.clock core (tr.sampleAction policy) τ e) d b := by
  let a := tr.sampleAction policy
  let σ := VirtualEpochs.clock core a τ e
  let σ' := VirtualEpochs.clock core a τ (e+1)
  let n := σ ω
  let m := σ' ω - n
  let x := tr.atTime n reference
  have hnm : n+m = σ' ω := Nat.add_sub_of_le
    (VirtualEpochs.clock_monotone core a τ ω (Nat.le_succ e))
  have hmτ : n+m ≤ τ ω := hnm ▸ VirtualEpochs.clock_le core a τ ω (e+1)
  change (restartTrace n).trajectory (tr.trajectory ω) ∈
    (policy.restartAt n x).tubePathEvent support core (policy.next n) inc
      (policy.coordinateHistory inc initial n) d b
  apply mem_iUnion.mpr
  refine ⟨m,?_⟩
  change (∀ k < m, (policy.restartAt n x).tubeAction ((restartTrace n).trajectory (tr.trajectory ω)) k ∈
      support → (policy.restartAt n x).tubeAction ((restartTrace n).trajectory (tr.trajectory ω)) k ≠
      policy.next n (tr.atTime n ω) → ∀ c ∈ core,
        (policy.restartAt n x).tubeReward inc c ((restartTrace n).trajectory (tr.trajectory ω)) k = 0) ∧
    ∀ c ∈ core, |policy.coordinateHistory inc initial n (tr.atTime n ω) c +
      ∑ k ∈ Finset.range m,
        (policy.restartAt n x).tubeReward inc c ((restartTrace n).trajectory (tr.trajectory ω)) k| ≤ d ∧
      (∑ k ∈ Finset.range m,
        if (policy.restartAt n x).tubeAction ((restartTrace n).trajectory (tr.trajectory ω)) k ∉ support then
          |(policy.restartAt n x).tubeReward inc c ((restartTrace n).trajectory (tr.trajectory ω)) k| else 0) ≤ b
  simp_rw [tr.tubeAction_restart_eq policy, tr.tubeReward_restart_eq policy (inc := inc)]
  constructor
  · intro k hk hSup hOther c hc
    have hh : n+k < VirtualEpochs.endTime core a τ σ ω :=
      lt_of_lt_of_eq (Nat.add_lt_add_left hk n) hnm
    have hNot : a (n+k) ω ∉ core := by
      intro hMem
      exact hOther (VirtualEpochs.endTime_same_core_action core a τ σ ω (Nat.le_add_right _ _) hh hMem)
    exact hPeeled (n+k) ((Nat.add_lt_add_left hk n).trans_le hmτ) hSup hNot c hc
  · intro c hc
    constructor
    · rw [← tr.coordinateHistory_add policy inc initial ω n m c]
      rw [hnm]
      exact hEndpoint c hc
    · let F (k : ℕ) := if a k ω ∉ support then |tr.coordinateIncrement policy inc c k ω| else 0
      have hF (k : ℕ) : 0 ≤ F k := by dsimp [F]; split <;> positivity
      change ∑ k ∈ Finset.range m, F (n+k) ≤ b
      have hb : ∑ k ∈ Finset.range (n+m), F k ≤ b := by
        apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmτ)
          (fun k _ _ => hF k)).trans
        exact hOutside c hc
      rw [Finset.sum_range_add] at hb
      exact (le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => hF k)).trans hb

end CausalTrace

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
