module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CausalLikelihood
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedLikelihood

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

universe u

/-- The observed finite histories of a measurable path space. Coherence
means that dropping the last observation gives the preceding history. -/
structure CausalTrace (Ω : Type*) (R Y : Type u) [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace Y] where
  atTime : (n : ℕ) → Ω → CausalHistory R Y n
  measurable_atTime : ∀ n, Measurable (atTime n)
  coherent : ∀ n ω, (atTime (n + 1) ω).1 = atTime n ω

namespace CausalTrace

noncomputable section

variable {Ω A : Type*} {R Y : Type u} [mΩ : MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace Y] [MeasurableSpace A]

/-- Information available when the policy has seen `n` samples. -/
@[instance_reducible] def historySigma (trace : CausalTrace Ω R Y) (n : ℕ) : MeasurableSpace Ω :=
  (inferInstance : MeasurableSpace (CausalHistory R Y n)).comap (trace.atTime n)

theorem historySigma_le (trace : CausalTrace Ω R Y) (n : ℕ) :
    trace.historySigma n ≤ mΩ :=
  (trace.measurable_atTime n).comap_le

theorem historySigma_succ (trace : CausalTrace Ω R Y) (n : ℕ) :
    trace.historySigma n ≤ trace.historySigma (n + 1) :=
  MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst (funext (trace.coherent n)).symm

/-- The conditional sampling model. The seed has the policy's law, and
given each current history the new observation is drawn from the kernel
for the action selected on that history. -/
structure HasCausalLaw (trace : CausalTrace Ω R Y) (μ : Measure Ω)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) : Prop where
  seed_law : μ.map (trace.atTime 0) = policy.seed
  step_law : ∀ n, μ.map (trace.atTime (n + 1)) =
    (μ.map (trace.atTime n)) ⊗ₘ (P.comap (policy.next n) (policy.next_measurable n))

/-- The conditional sampling model induces exactly the product-of-kernels
law for each finite history. -/
theorem HasCausalLaw.map_atTime {trace : CausalTrace Ω R Y} {μ : Measure Ω}
    {policy : CausalPolicy R Y A} {P : Kernel A Y}
    (h : trace.HasCausalLaw μ policy P) (n : ℕ) :
    μ.map (trace.atTime n) = policy.historyLaw P n := by
  induction n with
  | zero => exact h.seed_law
  | succ n ih =>
    rw [h.step_law n, ih]
    rfl

private theorem trim_withDensity_of_map {B : Type*} [mB : MeasurableSpace B]
    {f : Ω → B} (hf : Measurable f) {P Q : Measure Ω} {g : B → ℝ≥0∞} (hg : Measurable g)
    (h : Q.map f = (P.map f).withDensity g) :
    Q.trim hf.comap_le = (P.trim hf.comap_le).withDensity (g ∘ f) := by
  rw [← trim_withDensity hf.comap_le (hg.comp (comap_measurable f))]
  refine @Measure.ext Ω (mB.comap f) _ _ ?_
  intro s hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hpre : MeasurableSet[mB.comap f] (f ⁻¹' t) := MeasurableSpace.measurableSet_comap.mpr
    ⟨t, ht, rfl⟩
  rw [trim_measurableSet_eq hf.comap_le hpre, trim_measurableSet_eq hf.comap_le hpre]
  calc
    Q (f ⁻¹' t) = (Q.map f) t := (Measure.map_apply hf ht).symm
    _ = (P.map f).withDensity g t := congrArg (fun μ : Measure B => μ t) h
    _ = (P.withDensity (g ∘ f)) (f ⁻¹' t) := by
      rw [withDensity_apply _ ht, withDensity_apply _ (hf ht), setLIntegral_map ht hg hf]
      rfl

/-- The stopped likelihood identity for an event measurable at the stop,
derived from the causal observation kernels and a common seed law. -/
theorem stopped_causal_likelihood [Countable A] (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a)
    {μ ν : Measure Ω} (hμ : trace.HasCausalLaw μ policy P) (hν : trace.HasCausalLaw ν policy Q)
    (τ : Ω → ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[trace.historySigma n] (E ∩ {ω | τ ω = n})) :
    ν E = ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-
      policy.logLikelihood P Q (τ ω) (trace.atTime (τ ω) ω))) ∂μ := by
  apply stopped_likelihood_on_event μ ν trace.historySigma trace.historySigma_le
    (fun n ω => policy.logLikelihood P Q n (trace.atTime n ω))
    (fun n => (policy.measurable_logLikelihood P Q n).comp (comap_measurable (trace.atTime n)))
    τ E hE
  intro n
  apply trim_withDensity_of_map (trace.measurable_atTime n)
    ((policy.measurable_logLikelihood P Q n).neg.exp.ennreal_ofReal)
  rw [hμ.map_atTime n, hν.map_atTime n]
  exact policy.historyLaw_withDensity P Q hPQ hQP n

end

end CausalTrace

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
