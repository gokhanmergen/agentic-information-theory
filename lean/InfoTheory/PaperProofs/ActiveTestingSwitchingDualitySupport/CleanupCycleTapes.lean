module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TapeMarginal
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CleanupCycles
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.LocalRewardMGF

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {R Y : Type u} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]

variable (policy : CausalPolicy R Y A)

/-- Columns of the independent action tapes have the iid law of a
complete sweep, with one independent draw from each action. -/
theorem tapeLaw_map_cycle_observations (P : Kernel A Y) [IsMarkovKernel P] :
    (policy.tapeLaw P).map (fun z n a => z.2 (a,n)) =
      Measure.infinitePi (fun _ : ℕ => Measure.pi fun a : A => P a) := by
  let ν : Measure (A × ℕ → Y) := Measure.infinitePi (fun k : A × ℕ => P k.1)
  let swap (z : A × ℕ → Y) (k : ℕ × A) := z (k.2,k.1)
  let curry := MeasurableEquiv.curry ℕ A Y
  have hs : Measurable swap := Measurable.of_eval fun k => measurable_pi_apply _
  have hm : Measurable (swap ∘ Prod.snd : R × (A × ℕ → Y) → ℕ × A → Y) :=
    hs.comp measurable_snd
  change (policy.seed.prod ν).map (curry ∘ swap ∘ Prod.snd) = _
  rw [← Measure.map_map curry.measurable hm,
    ← Measure.map_map hs measurable_snd,Measure.map_snd_prod,
    policy.seed_probability.measure_univ,one_smul]
  have hν : ν.map swap = Measure.infinitePi (fun k : ℕ × A => P k.2) := by
    apply Measure.map_infinitePi_infinitePi_of_inj
    exact Prod.swap_injective
  rw [hν,Measure.infinitePi_map_curry (fun _ a => P a)]
  congr 1
  funext n
  exact Measure.infinitePi_eq_pi (fun a : A => P a)

theorem tapeLaw_iid_cycle_rewards (P : Kernel A Y) [IsMarkovKernel P]
    (g : (A → Y) → ℝ) (hg : Measurable g) :
    iIndepFun (fun n : ℕ => fun z : R × (A × ℕ → Y) => g (fun a => z.2 (a,n))) (policy.tapeLaw P) ∧
      ∀ n : ℕ, (policy.tapeLaw P).map (fun z => g (fun a => z.2 (a,n))) =
        (Measure.pi fun a : A => P a).map g := by
  let ν := Measure.pi (fun a : A => P a)
  let μ := policy.tapeLaw P
  let tape (z : R × (A × ℕ → Y)) (n : ℕ) (a : A) := z.2 (a,n)
  have ht : Measurable tape := Measurable.of_eval fun n =>
    Measurable.of_eval fun a => (measurable_pi_apply (a,n)).comp measurable_snd
  have law : μ.map tape = Measure.infinitePi (fun _ : ℕ => ν) :=
    policy.tapeLaw_map_cycle_observations P
  have hmarg (n : ℕ) : μ.map (fun z => g (tape z n)) = ν.map g := calc
    _ = (μ.map tape).map (g ∘ fun w : ℕ → A → Y => w n) :=
      (Measure.map_map (hg.comp (measurable_pi_apply n)) ht).symm
    _ = _ := by rw [law,← Measure.map_map hg (measurable_pi_apply n),Measure.infinitePi_map_eval]
  have hX (n : ℕ) : Measurable (fun z => g (tape z n)) :=
    hg.comp ((measurable_pi_apply n).comp ht)
  letI : IsProbabilityMeasure policy.seed := policy.seed_probability
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (policy.seed.prod (Measure.infinitePi (fun i : A × ℕ => P i.1))))
  refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hX).mpr ?_,hmarg⟩
  let gPi (w : ℕ → A → Y) (n : ℕ) := g (w n)
  change μ.map (gPi ∘ tape) = Measure.infinitePi (fun n => μ.map (fun z => g (tape z n)))
  simp_rw [hmarg]
  have hgPi : Measurable gPi := Measurable.of_eval fun n => hg.comp (measurable_pi_apply n)
  rw [← Measure.map_map hgPi ht,law]
  exact Measure.infinitePi_map_pi (fun _ : ℕ => ν) (fun _ => hg)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
