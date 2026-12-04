module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TapeMarginal
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {R Y A : Type u} {J : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [Fintype A] [DecidableEq A] [MeasurableSingletonClass A] [Fintype J]

variable (policy : CausalPolicy R Y A)

/-- A zero-variance, zero-drift coordinate contributes zero at every
adaptively selected time on a single event of probability one.
This is the condition used for actions removed by sink peeling. -/
theorem tape_zero_noise_ae (P : Kernel A Y) [IsMarkovKernel P]
    (g : A → J → Y → ℝ) (S : A → J → Prop)
    (hMean : ∀ a j, S a j → (∫ y, g a j y ∂P a) = 0)
    (hLp : ∀ a j, S a j → MemLp (g a j) 2 (P a))
    (hVar : ∀ a j, S a j → variance (g a j) (P a) = 0) :
    ∀ᵐ z ∂policy.tapeLaw P, ∀ k j, S (policy.tapeAction z k) j →
      g (policy.tapeAction z k) j (policy.tapeObservation z k) = 0 := by
  have hMarg (a : A) (n : ℕ) : (policy.tapeLaw P).map (fun z => z.2 (a,n)) = P a := by
    let f (z : R × (A × ℕ → Y)) (j : ℕ) := z.2 (a,j)
    change (policy.tapeLaw P).map ((fun x : ℕ → Y => x n) ∘ f) = _
    have hf : Measurable f := Measurable.of_eval fun j =>
      (measurable_pi_apply (a,j)).comp measurable_snd
    rw [← Measure.map_map (measurable_pi_apply n) hf,policy.tapeLaw_map_one_action,
      Measure.infinitePi_map_eval]
  have hAll (a : A) (n : ℕ) (j : J) :
      ∀ᵐ z ∂policy.tapeLaw P, S a j → g a j (z.2 (a,n)) = 0 := by
    by_cases hs : S a j
    · have hz := ae_eq_integral_of_variance_eq_zero (hLp a j hs) (hVar a j hs)
      rw [hMean a j hs,← hMarg a n] at hz
      have hm : Measurable fun z : R × (A × ℕ → Y) => z.2 (a,n) :=
        (measurable_pi_apply (a,n)).comp measurable_snd
      exact (ae_of_ae_map hm.aemeasurable hz).mono fun _ he _ => he
    · exact ae_of_all _ fun _ h => (hs h).elim
  have h := ae_all_iff.mpr fun a => ae_all_iff.mpr fun n => ae_all_iff.mpr (hAll a n)
  filter_upwards [h] with z hz k j hs
  let a := policy.tapeAction z k
  let n := policy.actionCount k (policy.tapeHistory k z) a
  exact hz a n j hs

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
