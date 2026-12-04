module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TapeRestart

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {R Y : Type u} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]

/-- A law on coherent trajectories satisfying the same one-step rules
has the same distribution on all measurable trajectory events. -/
theorem causalLaw_map_trajectory_eq_realized {Ω : Type*} [MeasurableSpace Ω]
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    (tr : CausalTrace Ω R Y) (μ : Measure Ω) [IsFiniteMeasure μ]
    (h : tr.HasCausalLaw μ policy P) :
    μ.map tr.trajectory = policy.realizedLaw P := by
  have h₀ := h.map_trajectory_restart_on 0 (E := Set.univ) MeasurableSet.univ
  rw [Measure.restrict_univ,h.map_atTime 0] at h₀
  exact h₀

/-- Independent tapes reproduce the law of the full operational
trajectory, so the representation also applies to arbitrarily late
stopping events. -/
theorem tape_map_trajectory_eq_realized (policy : CausalPolicy R Y A) (P : Kernel A Y)
    [IsMarkovKernel P] (a₀ : A) :
    (policy.tapeLaw P).map policy.tapeTrace.trajectory = policy.realizedLaw P := by
  letI : IsProbabilityMeasure policy.seed := policy.seed_probability
  letI : IsProbabilityMeasure (policy.tapeLaw P) := inferInstanceAs (IsProbabilityMeasure
    (policy.seed.prod (Measure.infinitePi (fun j : A × ℕ => P j.1))))
  exact policy.causalLaw_map_trajectory_eq_realized P policy.tapeTrace (policy.tapeLaw P)
    (policy.tapeTrace_hasCausalLaw P a₀)

/-- The restarted process, with all future history reindexed from zero,
has the independent fresh-tape representation on its full trajectory. -/
theorem restart_trajectory_eq_tape (policy : CausalPolicy R Y A) (P : Kernel A Y)
    [IsMarkovKernel P] (a₀ : A) (n : ℕ) (x : CausalHistory R Y n) :
    (policy.trajectoryRestart P n x).map (CausalTrace.restartTrace n).trajectory =
      ((policy.restartAt n x).tapeLaw P).map (policy.restartAt n x).tapeTrace.trajectory := by
  rw [(policy.restartAt n x).tape_map_trajectory_eq_realized P a₀]
  exact (policy.restartAt n x).causalLaw_map_trajectory_eq_realized P
    (CausalTrace.restartTrace n) (policy.trajectoryRestart P n x) (policy.restartAt_hasCausalLaw P n x)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
