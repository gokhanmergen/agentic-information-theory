module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TapeEpochFloor

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {R Y A : Type u} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]

/-- If a transverse coordinate already has the large starting value,
its centered walk and the active coordinate only need second moments.
The transverse variance can even be zero. -/
theorem tape_virtual_epoch_side (policy : CausalPolicy R Y A)
    (P : Kernel A Y) [IsMarkovKernel P] (a : A)
    (g : Y → ℝ × ℝ) (hg : Measurable g)
    (v₁ v₂ : ℝ) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hmean₁ : (∫ y, (g y).1 ∂P a) = 0) (hmean₂ : (∫ y, (g y).2 ∂P a) = 0)
    (hLp₁ : MemLp (fun y => (g y).1) 2 (P a)) (hLp₂ : MemLp (fun y => (g y).2) 2 (P a))
    (hvar₁ : variance (fun y => (g y).1) (P a) = v₁)
    (hvar₂ : variance (fun y => (g y).2) (P a) = v₂)
    (m h x₁ x₂ : ℝ) (hm : 1 ≤ m) (hh : h ≤ m/4)
    (hSide : x₁ ≤ -(m/2) ∨ (|x₁| < m/2 ∧ m ≤ |x₂|))
    (E : Set (R × (A × ℕ → Y)))
    (hE : E ⊆ oneEpochHit (epochWalk fun k z => (g (z.2 (a,k))).1)
      (epochWalk fun k z => (g (z.2 (a,k))).2) x₁ x₂ h) :
    (policy.tapeLaw P).real E ≤ 64*(v₁+v₂)/m := by
  let μ := policy.tapeLaw P
  let X (n : ℕ) (z : R × (A × ℕ → Y)) := g (z.2 (a,n))
  letI : IsProbabilityMeasure policy.seed := policy.seed_probability
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (policy.seed.prod (Measure.infinitePi (fun j : A × ℕ => P j.1))))
  have hX (n : ℕ) : Measurable (X n) :=
    hg.comp ((measurable_pi_apply (a,n)).comp measurable_snd)
  obtain ⟨hindep,hmap⟩ := policy.tapeLaw_iid_action_observations P a g hg
  have hid (n : ℕ) : IdentDistrib (X n) g μ (P a) :=
    ⟨(hX n).aemeasurable,hg.aemeasurable,hmap n⟩
  have hMax₁ : EpochMaximalBound (μ := μ) (epochWalk (fun k z => (X k z).1)) v₁ := by
    apply epoch_walk_maximal_bound _ (fun k => (measurable_fst.comp (hX k)).stronglyMeasurable)
      (hindep.comp (fun _ => Prod.fst) (fun _ => measurable_fst))
    · exact fun k => ((hid k).comp measurable_fst).memLp_iff.mpr hLp₁
    · exact fun k => ((hid k).comp measurable_fst).integral_eq.trans hmean₁
    · exact fun k => ((hid k).comp measurable_fst).variance_eq.trans hvar₁
  have hMax₂ : EpochMaximalBound (μ := μ) (epochWalk (fun k z => (X k z).2)) v₂ := by
    apply epoch_walk_maximal_bound _ (fun k => (measurable_snd.comp (hX k)).stronglyMeasurable)
      (hindep.comp (fun _ => Prod.snd) (fun _ => measurable_snd))
    · exact fun k => ((hid k).comp measurable_snd).memLp_iff.mpr hLp₂
    · exact fun k => ((hid k).comp measurable_snd).integral_eq.trans hmean₂
    · exact fun k => ((hid k).comp measurable_snd).variance_eq.trans hvar₂
  let N := ⌈m⌉₊
  have hN : m ≤ (N:ℝ) := Nat.le_ceil m
  have hN' : (N:ℝ) ≤ 2*m := by
    have hl : (N:ℝ) < m+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  exact (measureReal_mono hE).trans
    (one_epoch_side_cases_bound _ _ hv₁ hv₂ hMax₁ hMax₂ (by linarith) hN hN' hh hSide)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
