module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.InfiniteEpoch

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Function

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

universe u

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace Y] [MeasurableSpace A] [Countable A]

/-- Change hypothesis in the expectation of a nonnegative function of the
stopped history. The stopping event and each history test are measurable
at the corresponding entry time. -/
theorem stopped_history_likelihood (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a)
    {μ ν : Measure Ω} (hμ : trace.HasCausalLaw μ policy P) (hν : trace.HasCausalLaw ν policy Q)
    (τ : Ω → ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[trace.historySigma n] (E ∩ {ω | τ ω = n}))
    (g : (n : ℕ) → CausalHistory R Y n → ℝ≥0∞) (hg : ∀ n, Measurable (g n)) :
    ∫⁻ ω in E, g (τ ω) (trace.atTime (τ ω) ω) ∂ν =
      ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q (τ ω)
        (trace.atTime (τ ω) ω))) * g (τ ω) (trace.atTime (τ ω) ω) ∂μ := by
  let T (n : ℕ) := E ∩ {ω | τ ω = n}
  have hT n : MeasurableSet (T n) := trace.historySigma_le n _ (hE n)
  have hdisj : Pairwise (Disjoint on T) := by
    intro n j hne
    exact Set.disjoint_left.mpr fun _ hn hj => hne (hn.2.symm.trans hj.2)
  have hcover : (⋃ n, T n) = E := by
    ext ω
    simp [T]
  rw [← hcover, lintegral_iUnion hT hdisj, lintegral_iUnion hT hdisj]
  apply tsum_congr
  intro n
  let L : CausalHistory R Y n → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q n x))
  have hL : Measurable L := (policy.measurable_logLikelihood P Q n).neg.exp.ennreal_ofReal
  obtain ⟨S,hS,hpre⟩ := MeasurableSpace.measurableSet_comap.mp (hE n)
  change trace.atTime n ⁻¹' S = T n at hpre
  have hνmap : ν.map (trace.atTime n) = (μ.map (trace.atTime n)).withDensity L := by
    rw [hν.map_atTime n, hμ.map_atTime n]
    exact policy.historyLaw_withDensity P Q hPQ hQP n
  calc
    _ = ∫⁻ ω in T n, g n (trace.atTime n ω) ∂ν :=
      setLIntegral_congr_fun (hT n) fun _ hω => by rw [hω.2]
    _ = ∫⁻ x in S, g n x ∂ν.map (trace.atTime n) := by
      rw [← hpre, setLIntegral_map hS (hg n) (trace.measurable_atTime n)]
    _ = ∫⁻ x in S, (L * g n) x ∂μ.map (trace.atTime n) := by
      rw [hνmap, setLIntegral_withDensity_eq_setLIntegral_mul _ hL (hg n) hS]
    _ = ∫⁻ ω in T n, (L * g n) (trace.atTime n ω) ∂μ := by
      rw [← hpre, setLIntegral_map hS (hL.mul (hg n)) (trace.measurable_atTime n)]
    _ = _ := setLIntegral_congr_fun (hT n) fun _ hω => by
      rw [hω.2]
      rfl

/-- Change hypothesis on the stopped prefix, and evaluate the later
observation-dependent test using the continuation law of the changed
hypothesis. This is the stopped converse's weighted continuation formula
for a finite horizon. -/
theorem stopped_finite_continuation_likelihood (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a)
    {μ ν : Measure Ω} (hμ : trace.HasCausalLaw μ policy P) (hν : trace.HasCausalLaw ν policy Q)
    (τ : Ω → ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[trace.historySigma n] (E ∩ {ω | τ ω = n})) (k : ℕ)
    (f : (n : ℕ) → CausalHistory R Y (n+k) → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) :
    ∫⁻ ω in E, f (τ ω) (trace.atTime (τ ω+k) ω) ∂ν =
      ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q (τ ω)
        (trace.atTime (τ ω) ω))) *
        (∫⁻ y, f (τ ω) y ∂policy.restartKernel Q (τ ω) k (trace.atTime (τ ω) ω)) ∂μ := by
  rw [hν.setLIntegral_stopped_restart τ E hE k f hf]
  exact trace.stopped_history_likelihood policy P Q hPQ hQP hμ hν τ E hE
    (fun n x => ∫⁻ y, f n y ∂policy.restartKernel Q n k x) (fun n => (hf n).lintegral_kernel)

/-- The stopped-prefix likelihood also weights continuation tests depending
on the entire future trajectory, including a later decision at an
unbounded stopping time when that decision is a measurable path test. -/
theorem stopped_trajectory_continuation_likelihood (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a)
    {μ ν : Measure Ω} [IsFiniteMeasure ν]
    (hμ : trace.HasCausalLaw μ policy P) (hν : trace.HasCausalLaw ν policy Q)
    (τ : Ω → ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[trace.historySigma n] (E ∩ {ω | τ ω = n}))
    (f : ℕ → ((i : ℕ) → CausalHistory R Y i) → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) :
    ∫⁻ ω in E, f (τ ω) (trace.trajectory ω) ∂ν =
      ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q (τ ω)
        (trace.atTime (τ ω) ω))) *
        (∫⁻ y, f (τ ω) y ∂policy.trajectoryRestart Q (τ ω) (trace.atTime (τ ω) ω)) ∂μ := by
  rw [hν.setLIntegral_stopped_trajectory_restart τ E hE f hf]
  exact trace.stopped_history_likelihood policy P Q hPQ hQP hμ hν τ E hE
    (fun n x => ∫⁻ y, f n y ∂policy.trajectoryRestart Q n x) (fun n => (hf n).lintegral_kernel)

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
