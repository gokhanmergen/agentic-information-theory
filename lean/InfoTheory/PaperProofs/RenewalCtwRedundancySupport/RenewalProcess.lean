import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.IidMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Dynamics.Ergodic.Ergodic

/-! A stationary renewal process as a factor of the regenerative countdown chain. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Function

private abbrev Gaps := ℕ → ℕ

/-- Delay until the next renewal and the independent stream of future gaps. -/
abbrev RenewalState := ℕ × Gaps

def streamShift {α : Type*} (z : ℕ → α) : ℕ → α := fun i => z (i + 1)

private theorem measurable_streamShift {α : Type*} [MeasurableSpace α] :
    Measurable (streamShift (α := α)) :=
  Measurable.of_eval (fun i => measurable_pi_apply (i + 1))

/-- Each renewal consumes a fresh gap. Between renewals the residual delay counts down. -/
def renewalStep : RenewalState → RenewalState
  | (0, z) => (z 0, streamShift z)
  | (d + 1, z) => (d, z)

theorem renewalStep_measurable : Measurable renewalStep := by
  apply measurable_from_prod_countable_right
  intro d
  cases d
  · exact (measurable_pi_apply 0).prodMk measurable_streamShift
  · exact measurable_const.prodMk measurable_id

/-- The binary trajectory is one at precisely the zero-delay states. -/
def renewalTrajectory (s : RenewalState) (i : ℕ) : Bool :=
  decide (((renewalStep^[i]) s).1 = 0)

theorem renewalTrajectory_measurable : Measurable renewalTrajectory := by
  apply Measurable.of_eval
  intro i
  exact (measurable_of_countable (fun d : ℕ => decide (d = 0))).comp
    (measurable_fst.comp (renewalStep_measurable.iterate i))

theorem renewalTrajectory_semiconj :
    Function.Semiconj renewalTrajectory renewalStep streamShift := by
  intro s
  funext i
  simp only [renewalTrajectory, streamShift, Function.iterate_succ_apply]
  rfl

private noncomputable def iidStream (gap : PMF ℕ) : Measure Gaps :=
  Measure.infinitePi (fun _ : ℕ => gap.toMeasure)

private instance iidStream_isProbability (gap : PMF ℕ) : IsProbabilityMeasure (iidStream gap) := by
  unfold iidStream
  infer_instance

private theorem iidStream_map_shift (gap : PMF ℕ) :
    (iidStream gap).map streamShift = iidStream gap :=
  Measure.map_infinitePi_infinitePi_of_inj (show Function.Injective (fun i : ℕ => i + 1) from
    fun i j h => Nat.add_right_cancel h)

private theorem iidStream_map_head_tail (gap : PMF ℕ) :
    (iidStream gap).map (fun z => (z 0, streamShift z)) = gap.toMeasure.prod (iidStream gap) := by
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ => gap.toMeasure)
    (X := fun _ (t : ℕ) => t) (fun _ => measurable_id)
  have hI := hi.indepFun_set ({0} : Set ℕ) {i | 0 < i} (by simp [Set.disjoint_left])
    (fun i => measurable_pi_apply i)
  have hhead : Measurable (fun f : (↑({0} : Set ℕ) → ℕ) => f ⟨0, by simp⟩) :=
    measurable_pi_apply _
  have htail : Measurable (fun f : (↑{i : ℕ | 0 < i} → ℕ) =>
      fun i : ℕ => f ⟨i + 1, Nat.zero_lt_succ i⟩) :=
    Measurable.of_eval (fun i => measurable_pi_apply _)
  have hind : IndepFun (fun z : Gaps => z 0) streamShift (iidStream gap) :=
    hI.comp hhead htail
  rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable measurable_streamShift.aemeasurable,
    iidStream_map_shift]
  exact congrArg (fun μ => μ.prod (iidStream gap))
    (Measure.infinitePi_map_eval (fun _ : ℕ => gap.toMeasure) 0)

private theorem iidStream_shift_zero_one (gap : PMF ℕ) {S : Set Gaps}
    (hS : MeasurableSet S) (hInv : streamShift ⁻¹' S = S) :
    iidStream gap S = 0 ∨ iidStream gap S = 1 := by
  let m (i : ℕ) := MeasurableSpace.comap (fun z : Gaps => z i) (inferInstance : MeasurableSpace ℕ)
  have hm (i : ℕ) : m i ≤ (inferInstance : MeasurableSpace Gaps) :=
    measurable_iff_comap_le.mp (measurable_pi_apply i)
  have hi : iIndep m (iidStream gap) := iIndepFun_infinitePi (P := fun _ : ℕ => gap.toMeasure)
    (X := fun _ (t : ℕ) => t) (fun _ => measurable_id)
  apply measure_zero_or_one_of_measurableSet_limsup_atTop hm hi
  rw [limsup_eq_iInf_iSup_of_nat']
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  have he (n : ℕ) : (fun z : Gaps => fun i : ℕ => z (i + n)) ⁻¹' S = S := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show (fun z : Gaps => fun i : ℕ => z (i + (n + 1))) =
          (fun z : Gaps => fun i : ℕ => z (i + n)) ∘ streamShift by rfl,
        Set.preimage_comp, ih, hInv]
  let drop (z : Gaps) (i : ℕ) := z (i + n)
  have hdrop : @Measurable Gaps Gaps (⨆ i : ℕ, m (i + n)) inferInstance drop := by
    rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro i
    rw [MeasurableSpace.comap_comp]
    exact le_iSup (fun i : ℕ => m (i + n)) i
  exact (he n) ▸ hdrop hS

/-- Equilibrium residual delay and independent future gaps. -/
noncomputable def renewalStateMeasure (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) :
    Measure RenewalState :=
  (forwardDelay gap hμ).toMeasure.prod (iidStream gap)

instance renewalStateMeasure_isProbability (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) :
    IsProbabilityMeasure (renewalStateMeasure gap hμ) := by
  unfold renewalStateMeasure
  infer_instance

theorem renewalState_stationary (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) :
    MeasurePreserving renewalStep (renewalStateMeasure gap hμ) (renewalStateMeasure gap hμ) := by
  refine ⟨renewalStep_measurable, ?_⟩
  unfold renewalStateMeasure
  symm
  apply Measure.prod_eq
  intro A B hA hB
  rw [Measure.map_apply renewalStep_measurable (hA.prod hB),
    Measure.prod_apply (renewalStep_measurable (hA.prod hB)), lintegral_countable']
  have he (d : ℕ) :
      iidStream gap ((Prod.mk d) ⁻¹' (renewalStep ⁻¹' (A ×ˢ B))) =
        (nextDelay gap d).toMeasure A * iidStream gap B := by
    cases d with
    | zero =>
      change iidStream gap ((fun z => (z 0, streamShift z)) ⁻¹' (A ×ˢ B)) = _
      rw [← Measure.map_apply ((measurable_pi_apply 0).prodMk measurable_streamShift) (hA.prod hB),
        iidStream_map_head_tail, Measure.prod_prod, nextDelay]
    | succ d =>
      rw [nextDelay, PMF.toMeasure_pure]
      by_cases hd : d ∈ A
      · rw [Measure.dirac_apply' _ hA, Set.indicator_of_mem hd, Pi.one_apply, one_mul]
        change iidStream gap {z | d ∈ A ∧ z ∈ B} = _
        simp [hd]
      · rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem hd, zero_mul]
        change iidStream gap {z | d ∈ A ∧ z ∈ B} = _
        simp [hd]
  simp_rw [he, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [show (∑' d, (nextDelay gap d).toMeasure A * iidStream gap B * forwardDelay gap hμ d) =
      (∑' d, forwardDelay gap hμ d * (nextDelay gap d).toMeasure A) * iidStream gap B by
        rw [← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro d
        ac_rfl,
    ← PMF.toMeasure_bind_apply _ _ A hA, forwardDelay_stationary]

/-- The stationary renewal process is invariant under the binary shift. -/
noncomputable def renewalProcess (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) :
    Measure (ℕ → Bool) := (renewalStateMeasure gap hμ).map renewalTrajectory

theorem renewalProcess_stationary (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) :
    MeasurePreserving streamShift (renewalProcess gap hμ) (renewalProcess gap hμ) := by
  refine ⟨measurable_streamShift, ?_⟩
  unfold renewalProcess
  rw [Measure.map_map measurable_streamShift renewalTrajectory_measurable,
    show streamShift ∘ renewalTrajectory = renewalTrajectory ∘ renewalStep from
      (funext renewalTrajectory_semiconj).symm,
    ← Measure.map_map renewalTrajectory_measurable renewalStep_measurable,
    (renewalState_stationary gap hμ).map_eq]

private theorem renewalStep_iterate_delay (d : ℕ) (z : Gaps) :
    (renewalStep^[d]) (d, z) = (0, z) := by
  induction d with
  | zero => rfl
  | succ d ih => simpa only [Function.iterate_succ_apply, renewalStep] using ih

private theorem renewalState_preErgodic (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) :
    PreErgodic renewalStep (renewalStateMeasure gap hμ) := by
  apply PreErgodic.of_preimage_eq_of_measurable renewalStep_measurable
    (renewalState_stationary gap hμ).quasiMeasurePreserving
  intro S hS hInv
  let B : Set Gaps := (Prod.mk 0) ⁻¹' S
  have hB : MeasurableSet B := (measurable_const.prodMk measurable_id) hS
  have hInv1 (s : RenewalState) : renewalStep s ∈ S ↔ s ∈ S := by
    change s ∈ renewalStep ⁻¹' S ↔ s ∈ S
    rw [hInv]
  have hInvN (n : ℕ) (s : RenewalState) : (renewalStep^[n]) s ∈ S ↔ s ∈ S := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ih, hInv1]
  have hBInv : streamShift ⁻¹' B = B := by
    ext z
    change (0, streamShift z) ∈ S ↔ (0, z) ∈ S
    rw [← renewalStep_iterate_delay (z 0) (streamShift z), hInvN]
    exact hInv1 (0, z)
  have hSprod : S = Set.univ ×ˢ B := by
    ext s
    obtain ⟨d, z⟩ := s
    change (d, z) ∈ S ↔ True ∧ (0, z) ∈ S
    rw [true_and, ← renewalStep_iterate_delay d z, hInvN]
  have hSmass : renewalStateMeasure gap hμ S = iidStream gap B := by
    rw [hSprod, renewalStateMeasure, Measure.prod_prod, measure_univ, one_mul]
  rw [eventuallyEmptyOrUniv_iff]
  rcases iidStream_shift_zero_one gap hB hBInv with h0 | h1
  · exact Or.inr ((compl_mem_ae_iff).2 (hSmass.trans h0))
  · exact Or.inl ((mem_ae_iff_prob_eq_one hS).2 (hSmass.trans h1))

/-- The stationary renewal process with finite mean is ergodic, including
periodic gap supports. -/
theorem renewalProcess_ergodic (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) :
    Ergodic streamShift (renewalProcess gap hμ) :=
  (show MeasurePreserving renewalTrajectory (renewalStateMeasure gap hμ)
      (renewalProcess gap hμ) from ⟨renewalTrajectory_measurable, rfl⟩).ergodic_of_ergodic_semiconj
    ⟨renewalState_stationary gap hμ, renewalState_preErgodic gap hμ⟩
    measurable_streamShift renewalTrajectory_semiconj

/-- The finite prefix of a stream, represented as a function on `Fin n`. -/
def streamPrefix {α : Type*} (n : ℕ) (z : ℕ → α) : Fin n → α := fun i => z i.val

private theorem streamPrefix_measurable {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (streamPrefix (α := α) n) :=
  Measurable.of_eval (fun i => measurable_pi_apply i.val)

private theorem emitGaps_eq_trajectory (n d : ℕ) (z : Gaps) :
    emitGaps n d (streamPrefix n z) = streamPrefix n (renewalTrajectory (d, z)) := by
  induction n generalizing d z with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext i
    cases i using Fin.cases with
    | zero => cases d <;> rfl
    | succ i =>
      cases d with
      | zero =>
        change emitGaps n (z 0) (streamPrefix n (streamShift z)) i =
          renewalTrajectory (0, z) (i.val + 1)
        rw [ih]
        exact congrFun (renewalTrajectory_semiconj (0, z)) i.val
      | succ d =>
        change emitGaps n d (streamPrefix n z) i = renewalTrajectory (d + 1, z) (i.val + 1)
        rw [ih]
        exact congrFun (renewalTrajectory_semiconj (d + 1, z)) i.val

private theorem iidStream_prefix (gap : PMF ℕ) (n : ℕ) :
    (iidStream gap).map (streamPrefix n) = (iidGaps gap n).toMeasure := by
  rw [iidGaps_toMeasure]
  change (Measure.infinitePi (fun _ : ℕ => gap.toMeasure)).map (fun z (i : Fin n) => z i.val) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

private theorem latentLaw_measure_eq_prod (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (n : ℕ) :
    (latentLaw gap hμ n).toMeasure =
      (forwardDelay gap hμ).toMeasure.prod (iidGaps gap n).toMeasure := by
  classical
  symm
  apply Measure.prod_eq
  intro A B hA hB
  rw [latentLaw, PMF.toMeasure_bind_apply _ _ _ (hA.prod hB)]
  have he (d : ℕ) :
      ((iidGaps gap n).map (Prod.mk d)).toMeasure (A ×ˢ B) =
        if d ∈ A then (iidGaps gap n).toMeasure B else 0 := by
    have hmeas : Measurable (Prod.mk d : (Fin n → ℕ) → ℕ × (Fin n → ℕ)) :=
      measurable_const.prodMk measurable_id
    rw [PMF.toMeasure_map_apply (Prod.mk d) (iidGaps gap n) _ hmeas (hA.prod hB)]
    by_cases hd : d ∈ A <;> simp [hd, show Prod.mk d ⁻¹' (A ×ˢ B) =
      {z | d ∈ A ∧ z ∈ B} from rfl]
  simp_rw [he, mul_ite, mul_zero]
  rw [PMF.toMeasure_apply_eq_tsum (forwardDelay gap hμ) A, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro d
  simp [Set.indicator, ite_mul]

/-- The stationary ergodic process realizes the same finite laws used in the
coding inequalities. -/
theorem renewalProcess_prefix (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (n : ℕ) :
    (renewalProcess gap hμ).map (streamPrefix n) = (renewalBlock gap hμ n).toMeasure := by
  let f : ℕ × (Fin n → ℕ) → Word n := fun z => emitGaps n z.1 z.2
  have hf : Measurable f := measurable_of_countable _
  rw [renewalProcess, Measure.map_map (streamPrefix_measurable n) renewalTrajectory_measurable,
    renewalBlock_eq_latentLaw, ← PMF.toMeasure_map _ _ hf, latentLaw_measure_eq_prod,
    ← iidStream_prefix, ← Measure.map_id (μ := (forwardDelay gap hμ).toMeasure),
    Measure.map_prod_map _ _ measurable_id (streamPrefix_measurable n), Measure.map_map hf
      (measurable_id.prodMap (streamPrefix_measurable n))]
  congr 1
  funext s
  exact (emitGaps_eq_trajectory n s.1 s.2).symm

end InfoTheory.PaperProofs.RenewalCtwRedundancy
