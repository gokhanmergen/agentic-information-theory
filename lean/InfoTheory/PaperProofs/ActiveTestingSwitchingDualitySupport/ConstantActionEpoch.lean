module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConditionalEpoch

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Function

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

private theorem restrict_compProd_left {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) [SFinite μ] (K : Kernel U V) [IsSFiniteKernel K]
    {E : Set U} (hE : MeasurableSet E) :
    (μ ⊗ₘ K).restrict (E ×ˢ Set.univ) = μ.restrict E ⊗ₘ K := by
  ext S hS
  rw [Measure.restrict_apply hS, Measure.compProd_apply (hS.inter (hE.prod MeasurableSet.univ)),
    Measure.compProd_apply hS, ← lintegral_indicator hE]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
    congr 1
    ext y
    simp [hx]
  · rw [Set.indicator_of_notMem hx]
    have he : Prod.mk x ⁻¹' (S ∩ E ×ˢ (Set.univ : Set V)) = ∅ := by
      ext y
      simp [hx]
    simp [he]

universe u

namespace CausalPolicy

variable {R Y : Type u} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
  [MeasurableSingletonClass A]

/-- Histories whose sampled actions follow a specified schedule. -/
def followedSchedule (policy : CausalPolicy R Y A) (act : ℕ → A) :
    (n : ℕ) → Set (CausalHistory R Y n)
  | 0 => Set.univ
  | n+1 => (followedSchedule policy act n ∩ policy.next n ⁻¹' {act n}) ×ˢ Set.univ

theorem measurableSet_followedSchedule (policy : CausalPolicy R Y A) (act : ℕ → A) :
    ∀ n, MeasurableSet (policy.followedSchedule act n)
  | 0 => MeasurableSet.univ
  | n+1 => ((measurableSet_followedSchedule policy act n).inter
        (policy.next_measurable n (measurableSet_singleton (act n)))).prod MeasurableSet.univ

/-- On a scheduled history event, changing to a different policy or
hypothesis does not change its law when the sampled kernels agree. -/
theorem restrict_historyLaw_followedSchedule_congr (policy alt : CausalPolicy R Y A)
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q] (act : ℕ → A)
    (hseed : policy.seed = alt.seed)
    (ha : ∀ n x, policy.next n x = act n → P (act n) = Q (alt.next n x)) :
    ∀ n, (policy.historyLaw P n).restrict (policy.followedSchedule act n) =
      (alt.historyLaw Q n).restrict (policy.followedSchedule act n)
  | 0 => congrArg (fun μ : Measure R => μ.restrict Set.univ) hseed
  | n+1 => by
      let E := policy.followedSchedule act n ∩ policy.next n ⁻¹' {act n}
      have hnext : MeasurableSet (policy.next n ⁻¹' {act n}) :=
        policy.next_measurable n (measurableSet_singleton (act n))
      have hE : MeasurableSet E := (policy.measurableSet_followedSchedule act n).inter hnext
      let K := P.comap (policy.next n) (policy.next_measurable n)
      let L := Q.comap (alt.next n) (alt.next_measurable n)
      change ((policy.historyLaw P n) ⊗ₘ K).restrict (E ×ˢ Set.univ) =
        ((alt.historyLaw Q n) ⊗ₘ L).restrict (E ×ˢ Set.univ)
      rw [restrict_compProd_left _ _ hE, restrict_compProd_left _ _ hE]
      have heq : (policy.historyLaw P n).restrict E = (alt.historyLaw Q n).restrict E := by
        have h := restrict_historyLaw_followedSchedule_congr policy alt P Q act hseed ha n
        rw [show E = policy.next n ⁻¹' {act n} ∩ policy.followedSchedule act n from Set.inter_comm _ _,
          ← Measure.restrict_restrict hnext, ← Measure.restrict_restrict hnext, h]
      rw [heq]
      apply Measure.compProd_congr
      filter_upwards [ae_restrict_mem hE] with x hx
      have hax : policy.next n x = act n := hx.2
      rw [Kernel.comap_apply, Kernel.comap_apply, hax]
      exact ha n x hax

/-- Histories whose realized samples have all been taken at action a. -/
def usedOnly (policy : CausalPolicy R Y A) (a : A) (n : ℕ) : Set (CausalHistory R Y n) :=
  policy.followedSchedule (fun _ => a) n

theorem measurableSet_usedOnly (policy : CausalPolicy R Y A) (a : A) (n : ℕ) :
    MeasurableSet (policy.usedOnly a n) :=
  policy.measurableSet_followedSchedule (fun _ => a) n

/-- Histories using only one action have the same law under two policies
with common randomization when their sampled kernels agree. -/
theorem restrict_historyLaw_usedOnly_congr (policy alt : CausalPolicy R Y A)
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q] {a : A}
    (hseed : policy.seed = alt.seed)
    (ha : ∀ n x, policy.next n x = a → P a = Q (alt.next n x)) :
    ∀ n, (policy.historyLaw P n).restrict (policy.usedOnly a n) =
      (alt.historyLaw Q n).restrict (policy.usedOnly a n) :=
  policy.restrict_historyLaw_followedSchedule_congr alt P Q (fun _ => a) hseed ha

/-- Observationally equivalent hypotheses have the same law on histories
that have used only their common action. -/
theorem restrict_historyLaw_usedOnly_eq (policy : CausalPolicy R Y A)
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q] {a : A} (ha : P a = Q a) :
    ∀ n, (policy.historyLaw P n).restrict (policy.usedOnly a n) =
      (policy.historyLaw Q n).restrict (policy.usedOnly a n) :=
  policy.restrict_historyLaw_usedOnly_congr policy P Q rfl (fun _ _ h => by rw [h]; exact ha)

/-- Keep the common seed and take an observation at the same action at
all times. -/
def repeatAction (policy : CausalPolicy R Y A) (a : A) : CausalPolicy R Y A where
  seed := policy.seed
  seed_probability := policy.seed_probability
  next := fun _ _ => a
  next_measurable := fun _ => measurable_const

/-- The first run at `a` may be analyzed using its constant-action
observation law, with the first-exit event evaluated by the actual policy. -/
theorem restrict_historyLaw_usedOnly_repeatAction (policy : CausalPolicy R Y A)
    (P : Kernel A Y) [IsMarkovKernel P] (a : A) (n : ℕ) :
    (policy.historyLaw P n).restrict (policy.usedOnly a n) =
      ((policy.repeatAction a).historyLaw P n).restrict (policy.usedOnly a n) :=
  policy.restrict_historyLaw_usedOnly_congr (policy.repeatAction a) P P rfl (fun _ _ _ => rfl) n

end CausalPolicy

namespace CausalTrace

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Observationally equivalent hypotheses assign equal probabilities to
an event at the stop when only their common action has been sampled. -/
theorem stopped_usedOnly_same_law (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    {a : A} (ha : P a = Q a) {μ ν : Measure Ω}
    (hμ : trace.HasCausalLaw μ policy P) (hν : trace.HasCausalLaw ν policy Q)
    (τ : Ω → ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[trace.historySigma n] (E ∩ {ω | τ ω = n}))
    (haction : ∀ ω ∈ E, trace.atTime (τ ω) ω ∈ policy.usedOnly a (τ ω)) : μ E = ν E := by
  let T (n : ℕ) := E ∩ {ω | τ ω = n}
  have hT n : MeasurableSet (T n) := trace.historySigma_le n _ (hE n)
  have hd : Pairwise (Disjoint on T) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)
  have hcover : (⋃ n, T n) = E := by
    ext ω
    simp [T]
  rw [← hcover, measure_iUnion hd hT, measure_iUnion hd hT]
  apply tsum_congr
  intro n
  obtain ⟨S,hS,hpre⟩ := MeasurableSpace.measurableSet_comap.mp (hE n)
  have hU : MeasurableSet (policy.usedOnly a n) := policy.measurableSet_usedOnly a n
  have hpre' : trace.atTime n ⁻¹' S = T n := hpre
  have hcap : trace.atTime n ⁻¹' (S ∩ policy.usedOnly a n) = T n := by
    ext ω
    constructor
    · intro hω
      rw [← hpre']
      exact hω.1
    · intro hω
      constructor
      · change ω ∈ trace.atTime n ⁻¹' S
        rwa [hpre']
      · have h := haction ω hω.1
        rwa [hω.2] at h
  rw [← hcap, ← Measure.map_apply (trace.measurable_atTime n) (hS.inter hU),
    ← Measure.map_apply (trace.measurable_atTime n) (hS.inter hU),
    hμ.map_atTime n, hν.map_atTime n, ← Measure.restrict_apply hS,
    ← Measure.restrict_apply hS, policy.restrict_historyLaw_usedOnly_eq P Q ha n]

omit [MeasurableSingletonClass A] in
theorem exists_initialRunExit (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (τ : Ω → ℕ) (a : A) (ω : Ω) :
    ∃ n, n = τ ω ∨ policy.next n (trace.atTime n ω) ≠ a :=
  ⟨τ ω, Or.inl rfl⟩

/-- First entry at which the policy has stopped or will leave action `a`.
If the first chosen action differs from `a`, the entry is time zero. -/
noncomputable def initialRunExit (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (τ : Ω → ℕ) (a : A) (ω : Ω) : ℕ := by
  classical
  exact Nat.find (exists_initialRunExit trace policy τ a ω)

omit [MeasurableSingletonClass A] in
theorem initialRunExit_le_stop (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (τ : Ω → ℕ) (a : A) (ω : Ω) :
    trace.initialRunExit policy τ a ω ≤ τ ω := by
  classical
  exact Nat.find_min' (exists_initialRunExit trace policy τ a ω) (Or.inl rfl)

omit [MeasurableSingletonClass A] in
private theorem initialRunExit_spec (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (τ : Ω → ℕ) (a : A) (ω : Ω) :
    let n := trace.initialRunExit policy τ a ω
    n = τ ω ∨ policy.next n (trace.atTime n ω) ≠ a := by
  classical
  exact Nat.find_spec (exists_initialRunExit trace policy τ a ω)

omit [MeasurableSingletonClass A] in
private theorem initialRunExit_min (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (τ : Ω → ℕ) (a : A) (ω : Ω)
    {k : ℕ} (hk : k < trace.initialRunExit policy τ a ω) :
    ¬ (k = τ ω ∨ policy.next k (trace.atTime k ω) ≠ a) := by
  classical
  exact Nat.find_min (exists_initialRunExit trace policy τ a ω) hk

omit [MeasurableSingletonClass A] in
/-- Every action chosen strictly before the initial-run exit is the
initial action. -/
theorem initialRunExit_next_eq (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (τ : Ω → ℕ) (a : A) (ω : Ω)
    {n : ℕ} (hn : n < trace.initialRunExit policy τ a ω) :
    policy.next n (trace.atTime n ω) = a :=
  not_ne_iff.mp fun h => trace.initialRunExit_min policy τ a ω hn (Or.inr h)

/-- The initial-run exit is measurable at its own history. -/
theorem measurableSet_initialRunExit_slice (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (τ : Ω → ℕ) (a : A)
    (hτ : ∀ n, MeasurableSet[trace.historySigma n] {ω | τ ω = n}) (n : ℕ) :
    MeasurableSet[trace.historySigma n] {ω | trace.initialRunExit policy τ a ω = n} := by
  let E (k : ℕ) := {ω | k = τ ω ∨ policy.next k (trace.atTime k ω) ≠ a}
  have hE k : MeasurableSet[trace.historySigma k] (E k) := by
    have ha : Measurable[trace.historySigma k] (policy.next k ∘ trace.atTime k) :=
      (policy.next_measurable k).comp (comap_measurable _)
    let _ : MeasurableSpace Ω := trace.historySigma k
    have hstop : MeasurableSet {ω | k = τ ω} := by
      simpa only [eq_comm] using hτ k
    exact hstop.union (ha (measurableSet_singleton a)).compl
  have hmono : Monotone trace.historySigma := monotone_nat_of_le_succ trace.historySigma_succ
  have hslice : {ω | trace.initialRunExit policy τ a ω = n} = E n ∩ ⋂ k : Fin n, (E k)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · intro hh
      have hs := trace.initialRunExit_spec policy τ a ω
      dsimp only at hs
      rw [hh] at hs
      exact ⟨hs, fun k => trace.initialRunExit_min policy τ a ω (by simpa only [hh] using k.isLt)⟩
    · rintro ⟨hExit,hEarly⟩
      have hle : trace.initialRunExit policy τ a ω ≤ n := by
        classical
        exact Nat.find_min' (exists_initialRunExit trace policy τ a ω) hExit
      refine le_antisymm hle (le_of_not_gt fun hlt => ?_)
      exact hEarly ⟨_,hlt⟩ (trace.initialRunExit_spec policy τ a ω)
  rw [hslice]
  let _ : MeasurableSpace Ω := trace.historySigma n
  refine (hE n).inter (MeasurableSet.iInter fun k => ?_)
  exact (hmono k.isLt.le _ (hE k)).compl

omit [MeasurableSingletonClass A] in
/-- Before the first exit all sampled observations use the initial action. -/
theorem usedOnly_initialRunExit (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (τ : Ω → ℕ) (a : A) (ω : Ω) :
    trace.atTime (trace.initialRunExit policy τ a ω) ω ∈
      policy.usedOnly a (trace.initialRunExit policy τ a ω) := by
  have hprefix : ∀ n, n ≤ trace.initialRunExit policy τ a ω →
      trace.atTime n ω ∈ policy.usedOnly a n := by
    intro n
    induction n with
    | zero => exact fun _ => Set.mem_univ _
    | succ n ih =>
      intro hn
      have he := trace.initialRunExit_min policy τ a ω hn
      change (trace.atTime (n+1) ω).1 ∈ policy.usedOnly a n ∩ policy.next n ⁻¹' {a} ∧ _
      rw [trace.coherent]
      exact ⟨⟨ih (Nat.le_of_succ_le hn), by simpa using fun h => he (Or.inr h)⟩, Set.mem_univ _⟩
  exact hprefix _ le_rfl

/-- Observational equivalence at the initial action implies equality on
every event measurable at the first stop or switch. -/
theorem initialRunExit_same_law (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    {a : A} (ha : P a = Q a) {μ ν : Measure Ω}
    (hμ : trace.HasCausalLaw μ policy P) (hν : trace.HasCausalLaw ν policy Q)
    (τ : Ω → ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[trace.historySigma n]
      (E ∩ {ω | trace.initialRunExit policy τ a ω = n})) : μ E = ν E :=
  trace.stopped_usedOnly_same_law policy P Q ha hμ hν _ E hE
    (fun ω _ => trace.usedOnly_initialRunExit policy τ a ω)

end CausalTrace

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
