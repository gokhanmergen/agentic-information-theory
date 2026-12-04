module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentNoncoreTapes
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedChernoffCoordinates
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.EpochTubeTrajectory

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

private theorem measurable_tape_crossing_sum {Y : Type*} [MeasurableSpace Y]
    (g : Y → ℝ) (hg : Measurable g) (x : ℝ) (N : ℕ) :
    Measurable fun (w : ℕ → Y) => ∑ n ∈ Finset.range N,
      cleanupCrossingReward (fun k (z : ℕ → Y) => g (z k)) x n w := by
  let X (k : ℕ) (w : ℕ → Y) := g (w k)
  have hX k : Measurable (X k) := hg.comp (measurable_pi_apply k)
  apply Finset.measurable_fun_sum
  intro n _
  change Measurable fun w => if epochWalk X n w < x then
    ENNReal.ofReal (epochWalk X (n+1) w-x) else 0
  exact Measurable.ite (measurableSet_lt (epochWalk_measurable X hX n) measurable_const)
    (((epochWalk_measurable X hX (n+1)).sub_const x).ennreal_ofReal) measurable_const

namespace CausalTrace

variable {R Y A : Type u} {Ω : Type*}
  [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace Ω]
  [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]

/-- At a stopped entry into a constant-action epoch, the expected sum of
crossing rewards up to the cap and before the next action change is
bounded by one constant times the probability of that entry event. -/
theorem exists_stopped_oneActionCrossingSum_bound
    (P : Kernel A Y) [IsMarkovKernel P] (a : A) (g : Y → ℝ) (hg : Measurable g)
    (hExp : 0 ∈ interior (integrableExpSet g (P a))) (hMean : 0 < ∫ y, g y ∂P a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (tr : CausalTrace Ω R Y) (p : CausalPolicy R Y A)
      (μ : Measure Ω) [IsProbabilityMeasure μ], tr.HasCausalLaw μ p P →
      ∀ (σ : Ω → ℕ) (E : Set Ω),
        (∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | σ ω = n})) →
        ∀ (level : (n : ℕ) → CausalHistory R Y n → ℝ), (∀ n, Measurable (level n)) →
        ∀ N : ℕ,
        (∫⁻ ω in E, oneActionCrossingSum
          (fun k y => p.next (σ ω+k) (CausalHistory.extendEquiv (σ ω) k y))
          a g (level (σ ω)) N ((restartTrace (σ ω)).trajectory (tr.trajectory ω)) ∂μ) ≤
          ENNReal.ofReal C*μ E := by
  obtain ⟨C,hC,hTape⟩ := oneActionCrossingSum_product_bound (P a) g hg hExp hMean
  refine ⟨C,hC,?_⟩
  intro tr p μ _ hLaw σ E hE level hLevel N
  let F (n : ℕ) := oneActionCrossingSum
    (fun k y => p.next (n+k) (CausalHistory.extendEquiv n k y)) a g (level n) N
  have hF n : Measurable (F n) :=
    measurable_oneActionCrossingSum _ (fun k =>
      (p.next_measurable (n+k)).comp (CausalHistory.extendEquiv n k).measurable)
      a g hg (level n) (hLevel n) N
  change (∫⁻ ω in E, F (σ ω) ((restartTrace (σ ω)).trajectory (tr.trajectory ω)) ∂μ) ≤ _
  rw [hLaw.setLIntegral_stopped_tape a σ E hE F hF]
  have hEm : MeasurableSet E := by
    have he : E = ⋃ n : ℕ, E ∩ {ω | σ ω = n} := by ext ω; simp
    rw [he]
    exact MeasurableSet.iUnion fun n => tr.historySigma_le n _ (hE n)
  calc
    _ ≤ ∫⁻ _ in E, ENNReal.ofReal C ∂μ := by
      apply setLIntegral_mono' hEm
      intro ω _
      let n := σ ω
      let x := tr.atTime n ω
      let r := p.restartAt n x
      let tape (z : CausalHistory R Y n × (A × ℕ → Y)) (k : ℕ) := z.2 (a,k)
      have ht : Measurable tape :=
        Measurable.of_eval fun k => (measurable_pi_apply (a,k)).comp measurable_snd
      have hlevel := r.ae_statistic_of_tape_dirac_seed P x (by rfl) (level n) (hLevel n)
      let G (v : ℕ → Y) := ∑ k ∈ Finset.range N,
        cleanupCrossingReward (fun k (w : ℕ → Y) => g (w k)) (level n x) k v
      have hG : Measurable G := measurable_tape_crossing_sum g hg _ N
      change (∫⁻ z, oneActionCrossingSum r.next a g (level n) N (r.tapeTrace.trajectory z)
        ∂r.tapeLaw P) ≤ ENNReal.ofReal C
      calc
        _ ≤ ∫⁻ z, G (tape z) ∂r.tapeLaw P := by
          apply lintegral_mono_ae
          filter_upwards [hlevel] with z hz
          simpa only [G,tape,hz] using r.oneActionCrossingSum_tape_bound z a g (level n) N
        _ = ∫⁻ v, G v ∂Measure.infinitePi (fun _ : ℕ => P a) := by
          rw [← lintegral_map hG ht,r.tapeLaw_map_one_action P a]
        _ ≤ _ := hTape _ _
    _ = _ := setLIntegral_const E _

end CausalTrace

namespace FixedChernoffBasis

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

/-- The scalar walk for cleanup of a single action has mean one and
inherits its finite moment-generating neighborhood from the active
likelihood rows. -/
theorem noncore_cleanup_increment (a : B.support)
    (hExp : ∀ j : B.active, 0 ∈ interior (integrableExpSet (B.ratio a.val j) (M.law i a.val))) :
    Measurable (fun y => -B.reward a.val a y) ∧
      0 ∈ interior (integrableExpSet (fun y => -B.reward a.val a y) (M.law i a.val)) ∧
      (∫ y, -B.reward a.val a y ∂M.law i a.val) = 1 := by
  refine ⟨(B.reward_measurable a a.val).neg,?_,?_⟩
  · simpa only [neg_one_mul] using reward_exp_interior_smul _ (-1)
      (B.reward_interior_exp a a.val hExp)
  · rw [integral_neg,B.reward_mean a a]
    simp

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.exists_stopped_oneActionCrossingSum_bound,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.noncore_cleanup_increment]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
