module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TapeMarginal
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.OneEpochFloor

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {R Y A : Type u} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]

variable (policy : CausalPolicy R Y A)

/-- Deleting the inactive pulls leaves the independent action walk, with
the width increased by the total displacement of outside actions. -/
theorem tape_virtual_epoch_subset_hit (a : A) (S : Set A) [DecidablePred (· ∈ S)]
    (hAct : a ∈ S) (g : Y → ℝ × ℝ)
    (inc : A → Y → ℝ × ℝ) (hInc : ∀ y, inc a y = ((g y).1-1,(g y).2))
    (τ : (R × (A × ℕ → Y)) → ℕ) (E : Set (R × (A × ℕ → Y)))
    (x₁ x₂ d b : ℝ)
    (hPeeled : ∀ z ∈ E, ∀ k < τ z, policy.tapeAction z k ∈ S → policy.tapeAction z k ≠ a →
      inc (policy.tapeAction z k) (policy.tapeObservation z k) = 0)
    (hEndpoint : ∀ z ∈ E,
      |x₁ + ∑ k ∈ Finset.range (τ z), (inc (policy.tapeAction z k) (policy.tapeObservation z k)).1| ≤ d ∧
      |x₂ + ∑ k ∈ Finset.range (τ z), (inc (policy.tapeAction z k) (policy.tapeObservation z k)).2| ≤ d)
    (hOutside : ∀ z ∈ E,
      (∑ k ∈ Finset.range (τ z), if policy.tapeAction z k ∉ S then
        |(inc (policy.tapeAction z k) (policy.tapeObservation z k)).1| else 0) ≤ b ∧
      (∑ k ∈ Finset.range (τ z), if policy.tapeAction z k ∉ S then
        |(inc (policy.tapeAction z k) (policy.tapeObservation z k)).2| else 0) ≤ b) :
    E ⊆ oneEpochHit (epochWalk fun k z => (g (z.2 (a,k))).1)
      (epochWalk fun k z => (g (z.2 (a,k))).2) x₁ x₂ (d+b) := by
  let X (n : ℕ) (z : R × (A × ℕ → Y)) := g (z.2 (a,n))
  intro z hz
  let n := τ z
  let t := policy.actionCount n (policy.tapeHistory n z) a
  have hp₁ := policy.virtual_epoch_coordinate_le z a S hAct (fun a y => (inc a y).1) n
    (fun k hk ha hn => congrArg Prod.fst (hPeeled z hz k hk ha hn))
  have hp₂ := policy.virtual_epoch_coordinate_le z a S hAct (fun a y => (inc a y).2) n
    (fun k hk ha hn => congrArg Prod.snd (hPeeled z hz k hk ha hn))
  have hPure₁ : (∑ j ∈ Finset.range t, (inc a (z.2 (a,j))).1) =
      epochWalk (fun k ω => (X k ω).1) t z - (t:ℝ) := by
    simp only [hInc,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one,epochWalk,X]
  have hPure₂ : (∑ j ∈ Finset.range t, (inc a (z.2 (a,j))).2) =
      epochWalk (fun k ω => (X k ω).2) t z := by
    simp [hInc,epochWalk,X]
  have hTrans (x actual pure : ℝ) (ha : |x+actual| ≤ d) (hp : |actual-pure| ≤ b) :
      |x+pure| ≤ d+b := by
    rw [show x+pure = (x+actual)-(actual-pure) by ring]
    exact (abs_sub _ _).trans (add_le_add ha hp)
  have hPr₁ := hTrans x₁ _ _ (hEndpoint z hz).1 (hp₁.trans (hOutside z hz).1)
  have hPr₂ := hTrans x₂ _ _ (hEndpoint z hz).2 (hp₂.trans (hOutside z hz).2)
  rw [hPure₁] at hPr₁
  rw [hPure₂] at hPr₂
  refine ⟨t,?_,hPr₂⟩
  have he : x₁-(t:ℝ)+epochWalk (fun k ω => (X k ω).1) t z =
      x₁+(epochWalk (fun k ω => (X k ω).1) t z-(t:ℝ)) := by ring
  rw [he]
  exact hPr₁


omit [MeasurableSpace R] in
/-- The floor constants depend on the selected observation law and
coordinate pair. They are uniform over the seed and the policy, so the
same constants apply to all restarted histories at random times. -/
theorem tape_virtual_epoch_floor_uniform (hBE : ShevtsovaBerryEsseen.{u})
    (P : Kernel A Y) [IsMarkovKernel P] (a : A) (S : Set A) [DecidablePred (· ∈ S)] (hAct : a ∈ S)
    (g : Y → ℝ × ℝ) (hg : Measurable g)
    (σ₁ σ₂ ρ₂ : ℝ) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂) (hρ₂ : 0 ≤ ρ₂)
    (hmean₁ : (∫ y, (g y).1 ∂P a) = 0) (hmean₂ : (∫ y, (g y).2 ∂P a) = 0)
    (hLp₁ : MemLp (fun y => (g y).1) 2 (P a))
    (hvar₁ : variance (fun y => (g y).1) (P a) = σ₁^2)
    (hvar₂ : variance (fun y => (g y).2) (P a) = σ₂^2)
    (hLp₂ : Integrable (fun y => |(g y).2|^3) (P a))
    (hThird : (∫ y, |(g y).2|^3 ∂P a) = ρ₂) :
    ∃ m₀ C₁ C₂ : ℝ, 16 ≤ m₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {R : Type u} [MeasurableSpace R] (policy : CausalPolicy R Y A),
      ∀ (inc : A → Y → ℝ × ℝ), (∀ y, inc a y = ((g y).1-1,(g y).2)) →
      ∀ (τ : (R × (A × ℕ → Y)) → ℕ) (E : Set (R × (A × ℕ → Y)))
        (m x₁ x₂ d b : ℝ), m₀ ≤ m → m ≤ max |x₁| |x₂| →
        1 ≤ d+b → d+b ≤ Real.sqrt m →
      (∀ z ∈ E, ∀ k < τ z, policy.tapeAction z k ∈ S → policy.tapeAction z k ≠ a →
        inc (policy.tapeAction z k) (policy.tapeObservation z k) = 0) →
      (∀ z ∈ E,
        |x₁ + ∑ k ∈ Finset.range (τ z), (inc (policy.tapeAction z k) (policy.tapeObservation z k)).1| ≤ d ∧
        |x₂ + ∑ k ∈ Finset.range (τ z), (inc (policy.tapeAction z k) (policy.tapeObservation z k)).2| ≤ d) →
      (∀ z ∈ E,
        (∑ k ∈ Finset.range (τ z), if policy.tapeAction z k ∉ S then
          |(inc (policy.tapeAction z k) (policy.tapeObservation z k)).1| else 0) ≤ b ∧
        (∑ k ∈ Finset.range (τ z), if policy.tapeAction z k ∉ S then
          |(inc (policy.tapeAction z k) (policy.tapeObservation z k)).2| else 0) ≤ b) →
      (policy.tapeLaw P).real E ≤ C₁*(d+b)/Real.sqrt m + C₂*m^(-(1/16):ℝ) := by
  classical
  obtain ⟨m₀,C₁,C₂,hm₀,hC₁,hC₂,hfloor⟩ := pathwise_one_epoch_floor hBE σ₁ σ₂ ρ₂ hσ₁ hσ₂ hρ₂
  refine ⟨m₀,C₁,C₂,hm₀,hC₁,hC₂,?_⟩
  intro R _ policy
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
  have hid' (n : ℕ) : IdentDistrib (X n) (X 0) μ μ := (hid n).trans (hid 0).symm
  have hi₁ := (hid 0).comp measurable_fst
  have hi₂ := (hid 0).comp measurable_snd
  have hAbs : Measurable (fun x : ℝ => |x|^3) := by fun_prop
  have hiAbs := hi₂.comp hAbs
  intro inc hInc τ E m x₁ x₂ d b hm hstart hmin hmax hPeeled hEndpoint hOutside
  have hBound := hfloor μ X hX hindep hid' (hi₁.integral_eq.trans hmean₁)
    (hi₂.integral_eq.trans hmean₂) (hi₁.memLp_iff.mpr hLp₁)
    (hi₁.variance_eq.trans hvar₁) (hi₂.variance_eq.trans hvar₂)
    (hiAbs.integrable_iff.mpr hLp₂) (hiAbs.integral_eq.trans hThird) m hm x₁ x₂
    hstart (d+b) hmin hmax
  exact (measureReal_mono (policy.tape_virtual_epoch_subset_hit a S hAct g inc hInc τ E x₁ x₂ d b
    hPeeled hEndpoint hOutside)).trans (by simpa only [oneEpochHit, max_le_iff] using hBound)

/-- The pathwise small-ball bound applies to an actual adaptive tape
epoch. The time of its endpoint can depend on observations from every
action. Only the outside-action displacement enters the confidence
window of the independent one-action walk. -/
theorem tape_virtual_epoch_floor (hBE : ShevtsovaBerryEsseen.{u})
    (P : Kernel A Y) [IsMarkovKernel P] (a : A) (S : Set A) [DecidablePred (· ∈ S)] (hAct : a ∈ S)
    (g : Y → ℝ × ℝ) (hg : Measurable g)
    (σ₁ σ₂ ρ₂ : ℝ) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂) (hρ₂ : 0 ≤ ρ₂)
    (hmean₁ : (∫ y, (g y).1 ∂P a) = 0) (hmean₂ : (∫ y, (g y).2 ∂P a) = 0)
    (hLp₁ : MemLp (fun y => (g y).1) 2 (P a))
    (hvar₁ : variance (fun y => (g y).1) (P a) = σ₁^2)
    (hvar₂ : variance (fun y => (g y).2) (P a) = σ₂^2)
    (hLp₂ : Integrable (fun y => |(g y).2|^3) (P a))
    (hThird : (∫ y, |(g y).2|^3 ∂P a) = ρ₂) :
    ∃ m₀ C₁ C₂ : ℝ, 16 ≤ m₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (inc : A → Y → ℝ × ℝ), (∀ y, inc a y = ((g y).1-1,(g y).2)) →
      ∀ (τ : (R × (A × ℕ → Y)) → ℕ) (E : Set (R × (A × ℕ → Y)))
        (m x₁ x₂ d b : ℝ), m₀ ≤ m → m ≤ max |x₁| |x₂| →
        1 ≤ d+b → d+b ≤ Real.sqrt m →
      (∀ z ∈ E, ∀ k < τ z, policy.tapeAction z k ∈ S → policy.tapeAction z k ≠ a →
        inc (policy.tapeAction z k) (policy.tapeObservation z k) = 0) →
      (∀ z ∈ E,
        |x₁ + ∑ k ∈ Finset.range (τ z), (inc (policy.tapeAction z k) (policy.tapeObservation z k)).1| ≤ d ∧
        |x₂ + ∑ k ∈ Finset.range (τ z), (inc (policy.tapeAction z k) (policy.tapeObservation z k)).2| ≤ d) →
      (∀ z ∈ E,
        (∑ k ∈ Finset.range (τ z), if policy.tapeAction z k ∉ S then
          |(inc (policy.tapeAction z k) (policy.tapeObservation z k)).1| else 0) ≤ b ∧
        (∑ k ∈ Finset.range (τ z), if policy.tapeAction z k ∉ S then
          |(inc (policy.tapeAction z k) (policy.tapeObservation z k)).2| else 0) ≤ b) →
      (policy.tapeLaw P).real E ≤ C₁*(d+b)/Real.sqrt m + C₂*m^(-(1/16):ℝ) := by
  obtain ⟨m₀,C₁,C₂,hm₀,hC₁,hC₂,h⟩ :=
    tape_virtual_epoch_floor_uniform hBE P a S hAct g hg σ₁ σ₂ ρ₂ hσ₁ hσ₂ hρ₂
      hmean₁ hmean₂ hLp₁ hvar₁ hvar₂ hLp₂ hThird
  exact ⟨m₀,C₁,C₂,hm₀,hC₁,hC₂,h policy⟩

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
