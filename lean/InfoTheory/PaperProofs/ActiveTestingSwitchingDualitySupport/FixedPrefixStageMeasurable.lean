module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixPhaseAExit
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageAbortBound

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace FixedPrefixPlan

variable {Ω H : Type*} {A R Y : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace H]
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [DecidableEq A] [Countable H]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

theorem measurable_epochEntry (k j : ℕ) : Measurable (T.epochEntry tr gain hGain k j) :=
  measurable_to_countable' fun n => tr.historySigma_le n _ (T.epochEntry_slice tr gain hGain k j n)

theorem measurable_epochExit (k j : ℕ) : Measurable (T.epochExit tr gain hGain k j) :=
  measurable_to_countable' fun n => tr.historySigma_le n _ (T.epochExit_slice tr gain hGain k j n)

theorem measurable_stageExit (k : ℕ) : Measurable (T.stageExit tr gain hGain k) :=
  measurable_to_countable' fun n => tr.historySigma_le n _ (T.stageExit_slice tr gain hGain k n)

theorem measurable_phaseAExit : Measurable (T.phaseAExit tr gain hGain) :=
  measurable_to_countable' fun n => tr.historySigma_le n _ (T.phaseAExit_slice tr gain hGain n)

theorem measurableSet_epochReached (k j : ℕ) :
    MeasurableSet (T.epochReached tr gain hGain k j) := by
  have he : T.epochReached tr gain hGain k j =
      ⋃ n, T.epochReached tr gain hGain k j ∩ {ω | T.epochEntry tr gain hGain k j ω=n} := by
    ext ω
    simp [and_comm]
  rw [he]
  exact MeasurableSet.iUnion fun n => tr.historySigma_le n _ (T.epochReached_slice tr gain hGain k j n)

theorem measurable_observedCoordinate_of_clock (c : A) {e : Ω → ℕ} (he : Measurable e) :
    Measurable (fun ω => T.observedCoordinate tr gain hGain c (e ω) ω) := by
  apply (measurable_from_prod_countable_left
    (f := fun wn : Ω × ℕ => T.observedCoordinate tr gain hGain c wn.2 wn.1) ?_).comp
    (measurable_id.prodMk he)
  intro n
  have hProj : Measurable (fun s : State H A => s.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact ((T.coordinate_measurable c).comp
    (hProj.comp ((T.controller gain hGain).measurable_replay n))).comp (tr.measurable_atTime n)

end FixedPrefixPlan

namespace FixedChernoffBasis

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

variable (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

theorem measurableSet_launchStageBad (k : ℕ) :
    MeasurableSet (B.launchStageBad start st q L k) := by
  let T := B.fixedPrefixLaunch start st q L
  let tr := launchTrace (Y := Y)
  let gain := B.deploymentGain
  let G := B.deploymentGain_measurable
  let F (j : Fin st.core.length) (c : st.core.toFinset) (s : ℕ) :=
    (T.epochReached tr gain G k j.val) ∩
    {ω | T.epochEntry tr gain G k j.val ω+s ≤ T.epochExit tr gain G k j.val ω ∧
      st.radius k < |T.observedCoordinate tr gain G c.val (T.epochEntry tr gain G k j.val ω+s) ω-
        T.observedCoordinate tr gain G c.val (T.epochEntry tr gain G k j.val ω) ω+
        (if c.val=T.stageAction k j.val then (s:ℝ) else 0)|}
  have he : B.launchStageBad start st q L k =
      ⋃ (j : Fin st.core.length) (c : st.core.toFinset) (s : ℕ), F j c s := by
    ext ω
    constructor
    · rintro ⟨j,hj,hLive,c,hc,s,hs,hm⟩
      exact mem_iUnion.mpr ⟨⟨j,hj⟩,mem_iUnion.mpr ⟨⟨c,List.mem_toFinset.mpr hc⟩,
        mem_iUnion.mpr ⟨s,hLive,hs,hm⟩⟩⟩
    · intro h
      obtain ⟨j,h⟩ := mem_iUnion.mp h
      obtain ⟨c,h⟩ := mem_iUnion.mp h
      obtain ⟨s,hLive,hs,hm⟩ := mem_iUnion.mp h
      exact ⟨j.val,j.isLt,hLive,c.val,List.mem_toFinset.mp c.property,s,hs,hm⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.iUnion
  intro c
  apply MeasurableSet.iUnion
  intro s
  have he := T.measurable_epochEntry tr gain G k j.val
  have hf := T.measurable_epochExit tr gain G k j.val
  have hE := he.add (measurable_const (a := s))
  have h₀ := T.measurable_observedCoordinate_of_clock tr gain G c.val he
  have hs := T.measurable_observedCoordinate_of_clock tr gain G c.val hE
  refine (T.measurableSet_epochReached tr gain G k j.val).inter ?_
  simpa only [← Set.ofPred_and,Pi.add_apply,Pi.sub_apply,Function.comp_apply] using
    (measurableSet_le hE hf).inter (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hs.sub h₀).add measurable_const)))

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
