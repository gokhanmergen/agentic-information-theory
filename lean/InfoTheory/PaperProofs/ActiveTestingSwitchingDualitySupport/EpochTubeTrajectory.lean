module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedTapeLaw
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TapeCoreEpoch

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {R Y A : Type u} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]

abbrev TubePath (R Y : Type u) [MeasurableSpace R] [MeasurableSpace Y] :=
  (n : ℕ) → CausalHistory R Y n

variable (policy : CausalPolicy R Y A)

def tubeAction (z : TubePath R Y) (k : ℕ) : A :=
  policy.next k (z k)

def tubeReward (inc : A → A → Y → ℝ) (c : A) (z : TubePath R Y) (k : ℕ) : ℝ :=
  inc (policy.tubeAction z k) c (z (k+1)).2

def tubeEnd (support core : Finset A) (activate : R → A)
    (inc : A → A → Y → ℝ) (start : R → A → ℝ) (d b : ℝ) (n : ℕ) :
    Set (TubePath R Y) :=
  {z | (∀ k < n, policy.tubeAction z k ∈ support →
      policy.tubeAction z k ≠ activate (z 0) → ∀ c ∈ core, policy.tubeReward inc c z k = 0) ∧
    ∀ c ∈ core, |start (z 0) c + ∑ k ∈ Finset.range n, policy.tubeReward inc c z k| ≤ d ∧
      (∑ k ∈ Finset.range n, if policy.tubeAction z k ∉ support then
        |policy.tubeReward inc c z k| else 0) ≤ b}

def tubePathEvent (support core : Finset A) (activate : R → A)
    (inc : A → A → Y → ℝ) (start : R → A → ℝ) (d b : ℝ) : Set (TubePath R Y) :=
  ⋃ n, policy.tubeEnd support core activate inc start d b n

theorem measurable_tubeAction (k : ℕ) : Measurable (fun z => policy.tubeAction z k) :=
  (policy.next_measurable k).comp (measurable_pi_apply k)

theorem measurable_tubeReward (inc : A → A → Y → ℝ)
    (hInc : ∀ a c, Measurable (inc a c)) (c : A) (k : ℕ) :
    Measurable (fun z => policy.tubeReward inc c z k) := by
  have h : Measurable (fun x : A × Y => inc x.1 c x.2) :=
    measurable_from_prod_countable_right fun a => hInc a c
  exact h.comp ((policy.measurable_tubeAction k).prodMk
    (measurable_snd.comp (measurable_pi_apply (k+1))))

theorem measurableSet_tubeEnd (support core : Finset A) (activate : R → A)
    (ha : Measurable activate) (inc : A → A → Y → ℝ) (hInc : ∀ a c, Measurable (inc a c))
    (start : R → A → ℝ) (hStart : ∀ c, Measurable (fun r => start r c))
    (d b : ℝ) (n : ℕ) :
    MeasurableSet (policy.tubeEnd support core activate inc start d b n) := by
  classical
  let ac (k : ℕ) (z : TubePath R Y) := policy.tubeAction z k
  let F (c : A) (k : ℕ) (z : TubePath R Y) := policy.tubeReward inc c z k
  let Good (k : ℕ) := {z : TubePath R Y | ac k z ∈ support ∧ ac k z ≠ activate (z 0)}
  let Z (c : A) (k : ℕ) := {z : TubePath R Y | F c k z = 0}
  let X (c : A) (z : TubePath R Y) := start (z 0) c + ∑ k ∈ Finset.range n, F c k z
  let U (c : A) (z : TubePath R Y) :=
    ∑ k ∈ Finset.range n, if ac k z ∉ support then |F c k z| else 0
  have hAct (k : ℕ) : Measurable (ac k) := policy.measurable_tubeAction k
  have hF (c : A) (k : ℕ) : Measurable (F c k) := policy.measurable_tubeReward inc hInc c k
  have hSup : MeasurableSet (support : Set A) := support.finite_toSet.measurableSet
  have hGood (k : ℕ) : MeasurableSet (Good k) := by
    have hSeed : Measurable (fun z : TubePath R Y => activate (z 0)) :=
      ha.comp (measurable_pi_apply (0:ℕ))
    exact (hSup.preimage (hAct k)).inter (measurableSet_eq_fun (hAct k) hSeed).compl
  have hZ (c : A) (k : ℕ) : MeasurableSet (Z c k) :=
    (measurableSet_singleton (0:ℝ)).preimage (hF c k)
  have hX (c : A) : Measurable (X c) := ((hStart c).comp (measurable_pi_apply (0:ℕ))).add
    (Finset.measurable_fun_sum _ fun k _ => hF c k)
  have hU (c : A) : Measurable (U c) :=
    Finset.measurable_fun_sum _ fun k _ =>
      Measurable.ite (hSup.preimage (hAct k)).compl (continuous_abs.measurable.comp (hF c k)) measurable_const
  have he : policy.tubeEnd support core activate inc start d b n =
      (⋂ k : Fin n, (Good k.val)ᶜ ∪ ⋂ c : core, Z c.val k.val) ∩
        ⋂ c : core, {z | |X c.val z| ≤ d} ∩ {z | U c.val z ≤ b} := by
    ext z
    simp only [tubeEnd,mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff,mem_inter_iff,
      Fin.forall_iff,Subtype.forall,Good,Z,X,U,ac,F]
    constructor
    · rintro ⟨h,hEnd⟩
      refine ⟨fun k hk => ?_,hEnd⟩
      by_cases hk' : policy.tubeAction z k ∈ support ∧ policy.tubeAction z k ≠ activate (z 0)
      · exact Or.inr (h k hk hk'.1 hk'.2)
      · exact Or.inl hk'
    · rintro ⟨h,hEnd⟩
      refine ⟨fun k hk hs hn => ?_,hEnd⟩
      exact (h k hk).resolve_left (fun h => h ⟨hs,hn⟩)
  rw [he]
  exact (MeasurableSet.iInter fun k : Fin n => (hGood k.val).compl.union
    (MeasurableSet.iInter fun c : core => hZ c.val k.val)).inter
    (MeasurableSet.iInter fun c : core =>
      (measurableSet_le (continuous_abs.measurable.comp (hX c.val)) measurable_const).inter
        (measurableSet_le (hU c.val) measurable_const))

theorem measurableSet_tubePathEvent (support core : Finset A) (activate : R → A)
    (ha : Measurable activate) (inc : A → A → Y → ℝ) (hInc : ∀ a c, Measurable (inc a c))
    (start : R → A → ℝ) (hStart : ∀ c, Measurable (fun r => start r c)) (d b : ℝ) :
    MeasurableSet (policy.tubePathEvent support core activate inc start d b) :=
  MeasurableSet.iUnion fun n => policy.measurableSet_tubeEnd support core activate ha inc hInc start hStart d b n

/-- A measurable statistic of the deterministic restart seed is
constant almost surely, even if the entire seed space lacks measurable
singletons. -/
theorem ae_statistic_of_tape_dirac_seed {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (P : Kernel A Y) [IsMarkovKernel P] (x : R) (hSeed : policy.seed = Measure.dirac x)
    (f : R → Z) (hf : Measurable f) :
    ∀ᵐ z ∂policy.tapeLaw P, f z.1 = f x := by
  unfold tapeLaw
  rw [hSeed,Measure.dirac_prod]
  have hMap : Measurable (Prod.mk x : (A × ℕ → Y) → R × (A × ℕ → Y)) :=
    measurable_const.prodMk measurable_id
  have he : MeasurableSet {z : R × (A × ℕ → Y) | f z.1 = f x} :=
    (measurableSet_singleton (f x)).preimage (hf.comp measurable_fst)
  exact (ae_map_iff hMap.aemeasurable he).mpr (ae_of_all _ fun _ => rfl)

/-- On independent tapes, a trajectory-level tube event is contained
almost surely in the corresponding tape test with deterministic
starting action and coordinates. -/
theorem tapePathEvent_le_of_coreEpochTube (P : Kernel A Y) [IsMarkovKernel P] (x : R)
    (hSeed : policy.seed = Measure.dirac x) (support core : Finset A) (activate : R → A)
    (ha : Measurable activate) (inc : A → A → Y → ℝ) (start : R → A → ℝ)
    (hStart : ∀ c, Measurable (fun r => start r c)) (d b : ℝ)
    (c : ℝ≥0∞)
    (hTube : ∀ τ : (R × (A × ℕ → Y)) → ℕ,
      (policy.tapeLaw P) (policy.coreEpochTube support core (activate x) inc (start x) τ d b) ≤ c) :
    (policy.tapeLaw P) (policy.tapeTrace.trajectory ⁻¹'
      policy.tubePathEvent support core activate inc start d b) ≤ c := by
  classical
  let E := policy.tapeTrace.trajectory ⁻¹' policy.tubePathEvent support core activate inc start d b
  let τ (z : R × (A × ℕ → Y)) : ℕ :=
    if h : ∃ n, policy.tapeTrace.trajectory z ∈ policy.tubeEnd support core activate inc start d b n
    then Nat.find h else 0
  have hA := policy.ae_statistic_of_tape_dirac_seed P x hSeed activate ha
  have hX := ae_all_iff.mpr fun a =>
    policy.ae_statistic_of_tape_dirac_seed P x hSeed (fun r => start r a) (hStart a)
  have hsub : ∀ᵐ z ∂policy.tapeLaw P, z ∈ E →
      z ∈ policy.coreEpochTube support core (activate x) inc (start x) τ d b := by
    filter_upwards [hA,hX] with z hz hx hE
    have h : ∃ n, policy.tapeTrace.trajectory z ∈
        policy.tubeEnd support core activate inc start d b n := mem_iUnion.mp hE
    have ht : policy.tapeTrace.trajectory z ∈ policy.tubeEnd support core activate inc start d b (τ z) := by
      simpa only [τ,dif_pos h] using Nat.find_spec h
    change (∀ k < τ z, policy.tapeAction z k ∈ support →
      policy.tapeAction z k ≠ activate z.1 → ∀ c ∈ core,
        inc (policy.tapeAction z k) c (policy.tapeObservation z k) = 0) ∧
      ∀ c ∈ core, |start z.1 c + ∑ k ∈ Finset.range (τ z),
        inc (policy.tapeAction z k) c (policy.tapeObservation z k)| ≤ d ∧
        (∑ k ∈ Finset.range (τ z), if policy.tapeAction z k ∉ support then
          |inc (policy.tapeAction z k) c (policy.tapeObservation z k)| else 0) ≤ b at ht
    simpa only [coreEpochTube, mem_setOf_eq,hz,hx] using ht
  exact (measure_mono_ae hsub).trans (hTube τ)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
