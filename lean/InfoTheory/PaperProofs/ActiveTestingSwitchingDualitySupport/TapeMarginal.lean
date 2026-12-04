module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TapeTrajectory

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {R Y : Type u} {A X : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace X] [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]

variable (policy : CausalPolicy R Y A)

/-- One coordinate tape is an independent sequence of the selected
action law, also in the presence of the common random seed and the
other action tapes. -/
theorem tapeLaw_map_one_action (P : Kernel A Y) [IsMarkovKernel P] (a : A) :
    (policy.tapeLaw P).map (fun z n => z.2 (a,n)) =
      Measure.infinitePi (fun _ : ℕ => P a) := by
  let ν := Measure.infinitePi (fun j : A × ℕ => P j.1)
  let f (x : A × ℕ → Y) (n : ℕ) := x (a,n)
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  change (policy.seed.prod ν).map (f ∘ Prod.snd) = _
  rw [← Measure.map_map hf measurable_snd,Measure.map_snd_prod]
  have hseed := policy.seed_probability.measure_univ
  rw [hseed,one_smul]
  apply Measure.map_infinitePi_infinitePi_of_inj
  intro n m h
  exact congrArg Prod.snd h

/-- Any measurable vector of action-observation increments is i.i.d.
along its tape, with its exact one-observation vector law. -/
theorem tapeLaw_iid_action_observations (P : Kernel A Y) [IsMarkovKernel P] (a : A)
    (g : Y → X) (hg : Measurable g) :
    iIndepFun (fun n : ℕ => fun z : R × (A × ℕ → Y) => g (z.2 (a,n))) (policy.tapeLaw P) ∧
      ∀ n : ℕ, (policy.tapeLaw P).map (fun z => g (z.2 (a,n))) = (P a).map g := by
  let μ := policy.tapeLaw P
  let f (z : R × (A × ℕ → Y)) (n : ℕ) := g (z.2 (a,n))
  letI : IsProbabilityMeasure policy.seed := policy.seed_probability
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (policy.seed.prod (Measure.infinitePi (fun j : A × ℕ => P j.1))))
  have hObs (n : ℕ) : Measurable fun z => f z n :=
    hg.comp ((measurable_pi_apply (a,n)).comp measurable_snd)
  let tape (z : R × (A × ℕ → Y)) (k : ℕ) := z.2 (a,k)
  have ht : Measurable tape :=
    Measurable.of_eval fun k => (measurable_pi_apply (a,k)).comp measurable_snd
  have htLaw : μ.map tape = Measure.infinitePi (fun _ : ℕ => P a) :=
    policy.tapeLaw_map_one_action P a
  have hmarg (n : ℕ) : μ.map (fun z => f z n) = (P a).map g := calc
    _ = (μ.map tape).map (g ∘ fun x : ℕ → Y => x n) :=
      (Measure.map_map (hg.comp (measurable_pi_apply n)) ht).symm
    _ = _ := by rw [htLaw, ← Measure.map_map hg (measurable_pi_apply n), Measure.infinitePi_map_eval]
  refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hObs).mpr ?_,hmarg⟩
  change μ.map f = Measure.infinitePi (fun n => μ.map (fun z => f z n))
  simp_rw [hmarg]
  let h (x : ℕ → Y) (n : ℕ) := g (x n)
  have hh : Measurable h := Measurable.of_eval fun n => hg.comp (measurable_pi_apply n)
  calc
    μ.map f = (μ.map tape).map h := (Measure.map_map hh ht).symm
    _ = _ := by
      rw [htLaw]
      exact Measure.infinitePi_map_pi (fun _ : ℕ => P a) (fun _ => hg)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
