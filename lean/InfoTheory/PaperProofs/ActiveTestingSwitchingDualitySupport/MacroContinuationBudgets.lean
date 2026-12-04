module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroStoppedMoments
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedEpochLikelihood
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.GoodHistory

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators Function

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace Y] [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

/-- The conditional expectation of a nonnegative path test at a random
entry is evaluated using the restart law under the specified hypothesis. -/
def continuationExpectation (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (P : Kernel A Y) [IsMarkovKernel P] (σ : Ω → ℕ)
    (f : ℕ → ((n : ℕ) → CausalHistory R Y n) → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, f (σ ω) x ∂policy.trajectoryRestart P (σ ω) (tr.atTime (σ ω) ω)

/-- Choose a measurable function from an indexed family using a
measurable integer-valued index. -/
theorem measurable_indexed {V : Type*} [MeasurableSpace V]
    (σ : Ω → ℕ) (hσ : Measurable σ) (f : ℕ → Ω → V)
    (hf : ∀ n, Measurable (f n)) : Measurable (fun ω => f (σ ω) ω) := by
  intro S hS
  have hEq : (fun ω => f (σ ω) ω) ⁻¹' S =
      ⋃ n, (σ ⁻¹' {n}) ∩ f n ⁻¹' S := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨σ ω, Set.mem_singleton _, h⟩
    · intro h
      obtain ⟨n, hn, hx⟩ := Set.mem_iUnion.mp h
      change σ ω = n at hn
      simpa only [Set.mem_preimage, hn] using hx
  rw [hEq]
  exact MeasurableSet.iUnion fun n => (hσ (measurableSet_singleton n)).inter (hf n hS)

omit [Countable A] [MeasurableSingletonClass A] in
theorem measurable_continuationExpectation (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    (σ : Ω → ℕ) (hσ : Measurable σ)
    (f : ℕ → ((n : ℕ) → CausalHistory R Y n) → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) :
    Measurable (tr.continuationExpectation policy P σ f) :=
  measurable_indexed σ hσ _ fun n => (hf n).lintegral_kernel.comp (tr.measurable_atTime n)

omit [Countable A] in
/-- Equal initial-action laws induce equal stopped-prefix integrals over
the same stopped-history event, even for functions of the full prefix. -/
theorem initialRunExit_setLIntegral_eq (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (τ : Ω → ℕ) (a : A) (ha : P a = Q a) {μ ν : Measure Ω}
    (hμ : tr.HasCausalLaw μ policy P) (hν : tr.HasCausalLaw ν policy Q)
    {E : Set Ω}
    (hE : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | tr.initialRunExit policy τ a ω = n}))
    (f : (n : ℕ) → CausalHistory R Y n → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) :
    let σ := tr.initialRunExit policy τ a
    (∫⁻ ω in E, f (σ ω) (tr.atTime (σ ω) ω) ∂μ) =
      ∫⁻ ω in E, f (σ ω) (tr.atTime (σ ω) ω) ∂ν := by
  dsimp only
  let σ := tr.initialRunExit policy τ a
  let S (n : ℕ) := E ∩ {ω | σ ω = n}
  have hSm n : MeasurableSet (S n) := tr.historySigma_le n _ (hE n)
  have hdis : Pairwise (Disjoint on S) := by
    intro n j hne
    exact Set.disjoint_left.mpr fun _ hn hj => hne (hn.2.symm.trans hj.2)
  have hcover : (⋃ n, S n) = E := by ext ω; simp [S]
  rw [← hcover, lintegral_iUnion hSm hdis, lintegral_iUnion hSm hdis]
  apply tsum_congr
  intro n
  have hmap : (μ.restrict (S n)).map (tr.atTime n) = (ν.restrict (S n)).map (tr.atTime n) := by
    ext T hT
    rw [Measure.map_apply (tr.measurable_atTime n) hT, Measure.map_apply (tr.measurable_atTime n) hT,
      Measure.restrict_apply (tr.measurable_atTime n hT),
      Measure.restrict_apply (tr.measurable_atTime n hT)]
    apply tr.initialRunExit_same_law policy P Q ha hμ hν τ
    intro k
    by_cases hk : k = n
    · subst k
      have hpre : MeasurableSet[tr.historySigma n] (tr.atTime n ⁻¹' T) :=
        (comap_measurable (tr.atTime n)) hT
      have heq : ((tr.atTime n ⁻¹' T) ∩ S n) ∩ {ω | σ ω = n} =
          (tr.atTime n ⁻¹' T) ∩ S n := by
        ext ω
        constructor
        · exact fun h => h.1
        · exact fun h => ⟨h,h.2.2⟩
      rw [heq]
      exact hpre.inter (hE n)
    · have heq : ((tr.atTime n ⁻¹' T) ∩ S n) ∩ {ω | σ ω = k} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun _ h => hk (h.2.symm.trans h.1.2.2)
      rw [heq]
      exact @MeasurableSet.empty Ω (tr.historySigma k)
  calc
    _ = ∫⁻ ω in S n, f n (tr.atTime n ω) ∂μ :=
      setLIntegral_congr_fun (hSm n) fun ω hω => by have hn : tr.initialRunExit policy τ a ω = n := hω.2; rw [hn]
    _ = ∫⁻ x, f n x ∂(μ.restrict (S n)).map (tr.atTime n) :=
      (lintegral_map (hf n) (tr.measurable_atTime n)).symm
    _ = ∫⁻ x, f n x ∂(ν.restrict (S n)).map (tr.atTime n) := by rw [hmap]
    _ = ∫⁻ ω in S n, f n (tr.atTime n ω) ∂ν :=
      lintegral_map (hf n) (tr.measurable_atTime n)
    _ = _ := setLIntegral_congr_fun (hSm n) fun ω hω => by have hn : tr.initialRunExit policy τ a ω = n := hω.2; rw [hn]

omit [Countable A] in
/-- A nonnegative real stopped-prefix reward has the same integral and
integrability under observationally equivalent hypotheses. -/
theorem initialRunExit_setIntegral_nonneg_eq (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (τ : Ω → ℕ) (a : A) (ha : P a = Q a) {μ ν : Measure Ω}
    (hμ : tr.HasCausalLaw μ policy P) (hν : tr.HasCausalLaw ν policy Q) (hσ : Measurable
      (tr.initialRunExit policy τ a)) {E : Set Ω}
    (hE : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | tr.initialRunExit policy τ a ω = n}))
    (f : (n : ℕ) → CausalHistory R Y n → ℝ) (hf : ∀ n, Measurable (f n))
    (hf₀ : ∀ n x, 0 ≤ f n x)
    (hI : IntegrableOn (fun ω => f (tr.initialRunExit policy τ a ω)
      (tr.atTime (tr.initialRunExit policy τ a ω) ω)) E ν) :
    let σ := tr.initialRunExit policy τ a
    let F := fun ω => f (σ ω) (tr.atTime (σ ω) ω)
    IntegrableOn F E μ ∧ (∫ ω in E, F ω ∂μ) = ∫ ω in E, F ω ∂ν := by
  dsimp only
  let σ := tr.initialRunExit policy τ a
  let F := fun ω => f (σ ω) (tr.atTime (σ ω) ω)
  have hF : Measurable F :=
    measurable_indexed _ hσ _ fun n => (hf n).comp (tr.measurable_atTime n)
  have hn (ρ : Measure Ω) : 0 ≤ᵐ[ρ.restrict E] F :=
    ae_of_all _ fun ω => hf₀ _ _
  have heq := tr.initialRunExit_setLIntegral_eq policy P Q τ a ha hμ hν hE
    (fun n x => ENNReal.ofReal (f n x)) (fun n => (hf n).ennreal_ofReal)
  change (∫⁻ ω in E, ENNReal.ofReal (F ω) ∂μ) =
    ∫⁻ ω in E, ENNReal.ofReal (F ω) ∂ν at heq
  refine ⟨⟨hF.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hn μ)).mpr ?_⟩, ?_⟩
  · rw [heq]
    exact (hasFiniteIntegral_iff_ofReal (hn ν)).mp hI.hasFiniteIntegral
  · rw [integral_eq_lintegral_of_nonneg_ae (hn μ) hF.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (hn ν) hF.aestronglyMeasurable, heq]

omit [Countable A] in
/-- Continuation error and cost integrals can use a single reference law
for the stopped history, while retaining their own future observation
kernels. -/
theorem initialRunExit_continuation_integral (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (τ : Ω → ℕ) (a : A) (ha : P a = Q a) {μ ν : Measure Ω} [IsFiniteMeasure ν]
    (hμ : tr.HasCausalLaw μ policy P) (hν : tr.HasCausalLaw ν policy Q)
    {E : Set Ω}
    (hE : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | tr.initialRunExit policy τ a ω = n}))
    (f : ℕ → ((n : ℕ) → CausalHistory R Y n) → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) :
    let σ := tr.initialRunExit policy τ a
    (∫⁻ ω in E, tr.continuationExpectation policy Q σ f ω ∂μ) =
      ∫⁻ ω in E, f (σ ω) (tr.trajectory ω) ∂ν := by
  dsimp only
  rw [hν.setLIntegral_stopped_trajectory_restart _ E hE f hf]
  exact tr.initialRunExit_setLIntegral_eq policy P Q τ a ha hμ hν hE
    (fun n x => ∫⁻ y, f n y ∂policy.trajectoryRestart Q n x)
    (fun n => (hf n).lintegral_kernel)

/-- The cross-hypothesis continuation retains the rival's future kernel
and weights the prefix by its exact stopped likelihood. The prefix may
be integrated under any representative of the current observational class. -/
theorem initialRunExit_weighted_continuation_integral (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P_ref P Q : Kernel A Y)
    [IsMarkovKernel P_ref] [IsMarkovKernel P] [IsMarkovKernel Q]
    (τ : Ω → ℕ) (a : A) (ha : P_ref a = P a)
    {μ_ref μ ν : Measure Ω} [IsFiniteMeasure ν]
    (href : tr.HasCausalLaw μ_ref policy P_ref) (hμ : tr.HasCausalLaw μ policy P)
    (hν : tr.HasCausalLaw ν policy Q) (hPQ : ∀ b, P b ≪ Q b) (hQP : ∀ b, Q b ≪ P b)
    {E : Set Ω}
    (hE : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | tr.initialRunExit policy τ a ω = n}))
    (f : ℕ → ((n : ℕ) → CausalHistory R Y n) → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) :
    let σ := tr.initialRunExit policy τ a
    (∫⁻ ω in E, ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q (σ ω)
      (tr.atTime (σ ω) ω))) * tr.continuationExpectation policy Q σ f ω ∂μ_ref) =
      ∫⁻ ω in E, f (σ ω) (tr.trajectory ω) ∂ν := by
  dsimp only
  rw [tr.stopped_trajectory_continuation_likelihood policy P Q hPQ hQP hμ hν _ E hE f hf]
  exact tr.initialRunExit_setLIntegral_eq policy P_ref P τ a ha href hμ hE
    (fun n x => ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q n x)) *
      ∫⁻ y, f n y ∂policy.trajectoryRestart Q n x)
    (fun n => ((policy.measurable_logLikelihood P Q n).neg.exp.ennreal_ofReal).mul
      (hf n).lintegral_kernel)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
