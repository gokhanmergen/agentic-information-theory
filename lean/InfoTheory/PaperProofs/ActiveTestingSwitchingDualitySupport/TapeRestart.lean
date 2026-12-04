module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TapeEpoch

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {R Y : Type u} {A Ω : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace Ω] [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]

namespace CausalPolicy

variable (policy : CausalPolicy R Y A)

/-- With the observed prefix fixed, the continuation kernel is the
law obtained by fresh independent tapes and the restarted action rule. -/
theorem restartKernel_map_eq_tape (P : Kernel A Y) [IsMarkovKernel P]
    (a₀ : A) (n k : ℕ) (x : CausalHistory R Y n) :
    (policy.restartKernel P n k x).map (CausalHistory.extendEquiv n k).symm =
      ((policy.restartAt n x).tapeLaw P).map ((policy.restartAt n x).tapeHistory k) := by
  rw [← policy.trajectoryRestart_map_restartTrace P n k x,
    (policy.restartAt_hasCausalLaw P n x).map_atTime,
    (policy.restartAt n x).tapeHistory_map_historyLaw P a₀ k]

end CausalPolicy

namespace CausalTrace

/-- On every event measurable at the epoch entry, conditional averaging
of a finite future-history test may be performed with independent
action tapes and the realized entry history supplied as the seed. -/
theorem HasCausalLaw.setLIntegral_restart_tape {tr : CausalTrace Ω R Y} {μ : Measure Ω}
    {policy : CausalPolicy R Y A} {P : Kernel A Y} [IsMarkovKernel P]
    (h : tr.HasCausalLaw μ policy P) (a₀ : A) (n k : ℕ)
    {E : Set Ω} (hE : MeasurableSet[tr.historySigma n] E)
    {f : CausalHistory (CausalHistory R Y n) Y k → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in E, f ((CausalHistory.extendEquiv n k).symm (tr.atTime (n+k) ω)) ∂μ =
      ∫⁻ ω in E,
        ∫⁻ z, f ((policy.restartAt n (tr.atTime n ω)).tapeHistory k z)
          ∂(policy.restartAt n (tr.atTime n ω)).tapeLaw P ∂μ := by
  have hmf : Measurable (f ∘ (CausalHistory.extendEquiv n k).symm) :=
    hf.comp (CausalHistory.extendEquiv n k).symm.measurable
  change (∫⁻ ω in E, (f ∘ (CausalHistory.extendEquiv n k).symm) (tr.atTime (n+k) ω) ∂μ) = _
  rw [h.setLIntegral_restart n k hE hmf]
  apply lintegral_congr
  intro ω
  let x := tr.atTime n ω
  change (∫⁻ y, f ((CausalHistory.extendEquiv n k).symm y) ∂policy.restartKernel P n k x) =
      ∫⁻ z, f ((policy.restartAt n x).tapeHistory k z) ∂(policy.restartAt n x).tapeLaw P
  rw [← lintegral_map hf (CausalHistory.extendEquiv n k).symm.measurable,
    policy.restartKernel_map_eq_tape P a₀ n k x,
    lintegral_map hf ((policy.restartAt n x).measurable_tapeHistory k)]

end CausalTrace

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
