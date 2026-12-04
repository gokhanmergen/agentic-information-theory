module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TapeTrajectory

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u

variable {Ω : Type*} {R Y : Type u} {A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A] [Fintype A]
    [DecidableEq A] [MeasurableSingletonClass A]

/-- The stopped conditional trajectory law can be evaluated with fresh
independent action tapes. A test can use the entry history as its seed and
can depend on all observations before the end of the epoch. -/
theorem HasCausalLaw.setLIntegral_stopped_tape {tr : CausalTrace Ω R Y} {μ : Measure Ω}
    [IsFiniteMeasure μ] {policy : CausalPolicy R Y A} {P : Kernel A Y} [IsMarkovKernel P]
    (h : tr.HasCausalLaw μ policy P) (a₀ : A) (σ : Ω → ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | σ ω = n}))
    (F : (n : ℕ) → ((k : ℕ) → CausalHistory (CausalHistory R Y n) Y k) → ℝ≥0∞)
    (hF : ∀ n, Measurable (F n)) :
    ∫⁻ ω in E, F (σ ω) ((restartTrace (σ ω)).trajectory (tr.trajectory ω)) ∂μ =
      ∫⁻ ω in E,
        ∫⁻ z, F (σ ω) ((policy.restartAt (σ ω) (tr.atTime (σ ω) ω)).tapeTrace.trajectory z)
          ∂(policy.restartAt (σ ω) (tr.atTime (σ ω) ω)).tapeLaw P ∂μ := by
  let G (n : ℕ) := F n ∘ (restartTrace n).trajectory
  have hG n : Measurable (G n) := (hF n).comp (restartTrace n).measurable_trajectory
  change (∫⁻ ω in E, G (σ ω) (tr.trajectory ω) ∂μ) = _
  rw [h.setLIntegral_stopped_trajectory_restart σ E hE G hG]
  apply lintegral_congr
  intro ω
  let n := σ ω
  let x := tr.atTime n ω
  change (∫⁻ z, F n ((restartTrace n).trajectory z) ∂policy.trajectoryRestart P n x) =
    ∫⁻ z, F n ((policy.restartAt n x).tapeTrace.trajectory z) ∂(policy.restartAt n x).tapeLaw P
  rw [← lintegral_map (hF n) (restartTrace n).measurable_trajectory,
    policy.restart_trajectory_eq_tape P a₀ n x,
    lintegral_map (hF n) (policy.restartAt n x).tapeTrace.measurable_trajectory]

/-- A uniform bound on restarted tape tests yields an unconditional stopping
event bound weighted by the probability of the entry event. -/
theorem HasCausalLaw.stopped_tape_event_bound {tr : CausalTrace Ω R Y} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {policy : CausalPolicy R Y A} {P : Kernel A Y} [IsMarkovKernel P]
    (h : tr.HasCausalLaw μ policy P) (a₀ : A) (σ : Ω → ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | σ ω = n}))
    (F : (n : ℕ) → Set ((k : ℕ) → CausalHistory (CausalHistory R Y n) Y k))
    (hF : ∀ n, MeasurableSet (F n)) (c : ℝ≥0∞)
    (hBound : ∀ ω ∈ E,
      (policy.restartAt (σ ω) (tr.atTime (σ ω) ω)).tapeLaw P
        ((policy.restartAt (σ ω) (tr.atTime (σ ω) ω)).tapeTrace.trajectory ⁻¹' F (σ ω)) ≤ c) :
    μ (E ∩ {ω | (restartTrace (σ ω)).trajectory (tr.trajectory ω) ∈ F (σ ω)}) ≤ c * μ E := by
  let S (n : ℕ) := E ∩ {ω | σ ω = n}
  have hS (n : ℕ) : MeasurableSet (S n) := tr.historySigma_le n _ (hE n)
  have hcover : (⋃ n, S n) = E := by ext ω; simp [S]
  have hEm : MeasurableSet E := hcover ▸ MeasurableSet.iUnion hS
  let f (n : ℕ) := (F n).indicator (fun _ => (1 : ℝ≥0∞))
  have hf n : Measurable (f n) := measurable_const.indicator (hF n)
  let B := {ω | (restartTrace (σ ω)).trajectory (tr.trajectory ω) ∈ F (σ ω)}
  have hBm : MeasurableSet (E ∩ B) := by
    have he : E ∩ B = ⋃ n, S n ∩ ((restartTrace n).trajectory ∘ tr.trajectory) ⁻¹' F n := by
      ext ω
      simp only [mem_iUnion,mem_inter_iff,mem_preimage,Function.comp_apply,S,B,mem_setOf_eq]
      exact ⟨fun ⟨he,hb⟩ => ⟨σ ω,⟨he,rfl⟩,hb⟩,
        fun ⟨n,⟨he,hn⟩,hb⟩ => ⟨he,by rw [hn]; exact hb⟩⟩
    rw [he]
    exact MeasurableSet.iUnion fun n =>
      (hS n).inter ((hF n).preimage ((restartTrace n).measurable_trajectory.comp tr.measurable_trajectory))
  have hInt : μ (E ∩ B) = ∫⁻ ω in E, f (σ ω) ((restartTrace (σ ω)).trajectory (tr.trajectory ω)) ∂μ := by
    rw [← one_mul (μ (E ∩ B)), ← lintegral_indicator_const hBm,
      ← lintegral_indicator hEm]
    apply lintegral_congr
    intro ω
    by_cases he : ω ∈ E <;> by_cases hb : ω ∈ B <;>
      simp [f,he,hb,show ((restartTrace (σ ω)).trajectory (tr.trajectory ω) ∈ F (σ ω)) = (ω ∈ B) from rfl]
  change μ (E ∩ B) ≤ _
  rw [hInt, h.setLIntegral_stopped_tape a₀ σ E hE f hf]
  calc
    _ ≤ ∫⁻ _ in E, c ∂μ := by
      apply setLIntegral_mono' hEm
      intro ω hω
      have hm := (policy.restartAt (σ ω) (tr.atTime (σ ω) ω)).tapeTrace.measurable_trajectory
      change (∫⁻ z, (F (σ ω)).indicator (fun _ => (1 : ℝ≥0∞))
        ((policy.restartAt (σ ω) (tr.atTime (σ ω) ω)).tapeTrace.trajectory z)
        ∂(policy.restartAt (σ ω) (tr.atTime (σ ω) ω)).tapeLaw P) ≤ c
      rw [lintegral_indicator_const_comp hm (hF (σ ω)),one_mul]
      exact hBound ω hω
    _ = _ := by rw [setLIntegral_const]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
