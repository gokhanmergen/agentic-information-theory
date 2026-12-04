module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSpliceAttach

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Function

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace FiniteController

variable {R Y A S U : Type u} {Ω : Type*} [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace S]
  [MeasurableSpace U] [MeasurableSpace Ω]

variable (p : FiniteController R Y S A) (a₀ : A) (tr : CausalTrace Ω R Y)

def spliceRestartIndex (ω : Ω) : ℕ × A :=
  let n := (p.stopped tr).time ω
  (n,p.splicePredecessor a₀ n (tr.atTime n ω))

theorem measurable_spliceRestartIndex : Measurable (p.spliceRestartIndex a₀ tr) :=
  (p.stopped tr).measurable_time.prodMk (CausalTrace.measurable_indexed _ (p.stopped tr).measurable_time _
    (fun n => (p.measurable_splicePredecessor a₀ n).comp (tr.measurable_atTime n)))

def spliceRestartSlice (j : ℕ × A) : Set Ω :=
  tr.atTime j.1 ⁻¹' p.spliceEntry a₀ j.1 2 j.2

theorem measurableSet_spliceRestartSlice_history (j : ℕ×A) :
    MeasurableSet[tr.historySigma j.1] (p.spliceRestartSlice a₀ tr j) :=
  MeasurableSpace.measurableSet_comap.mpr ⟨_,p.measurableSet_spliceEntry a₀ j.1 2 j.2,rfl⟩

theorem measurableSet_spliceRestartSlice (j : ℕ×A) :
    MeasurableSet (p.spliceRestartSlice a₀ tr j) :=
  tr.measurable_atTime _ (p.measurableSet_spliceEntry a₀ _ _ _)

theorem mem_spliceRestartSlice (ω : Ω) (j : ℕ×A) :
    ω ∈ p.spliceRestartSlice a₀ tr j ↔
      (p.stopped tr).report ω = 1 ∧ p.spliceRestartIndex a₀ tr ω = j := by
  change tr.atTime j.1 ω ∈ p.spliceEntry a₀ j.1 (1+1) j.2 ↔ _
  rw [p.mem_spliceEntry_atTime tr ω a₀ j.2 j.1 1]
  constructor
  · rintro ⟨ht,hr,ha⟩
    exact ⟨hr, Prod.ext ht ((congrArg (fun n => p.splicePredecessor a₀ n (tr.atTime n ω)) ht).trans ha)⟩
  · rintro ⟨hr,hj⟩
    have ht : (p.stopped tr).time ω = j.1 := congrArg Prod.fst hj
    have ha := congrArg Prod.snd hj
    exact ⟨ht,hr,(congrArg (fun n => p.splicePredecessor a₀ n (tr.atTime n ω)) ht).symm.trans ha⟩

private theorem spliceRestart_iUnion :
    (⋃ j, p.spliceRestartSlice a₀ tr j) = {ω | (p.stopped tr).report ω = 1} := by
  ext ω
  simp [p.mem_spliceRestartSlice a₀ tr]

private theorem spliceRestart_disjoint : Pairwise (Disjoint on p.spliceRestartSlice a₀ tr) := by
  intro j j' hne
  apply Set.disjoint_left.mpr
  intro ω h h'
  exact hne (((p.mem_spliceRestartSlice a₀ tr ω j).mp h).2.symm.trans
    ((p.mem_spliceRestartSlice a₀ tr ω j').mp h').2)

/-- Convert a uniform conditional bound for a suffix observable into
a bound on the exact contribution of all restart paths. -/
theorem splice_lintegral_restart_bounds (f : A → FiniteController PUnit.{u+1} Y U A)
    (target : ℕ) (seed : Measure R) [IsProbabilityMeasure seed]
    (P : Kernel A Y) [IsMarkovKernel P] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hLaw : tr.HasCausalLaw μ ((p.spliceFallback f a₀ target).policy seed) P)
    (G : (ℕ×A) → ((m : ℕ) → CausalHistory R Y m) → ℝ≥0∞)
    (hG : ∀ j, Measurable (G j)) (lo hi : ℝ≥0∞)
    (h : ∀ (j : ℕ×A) (x : CausalHistory R Y j.1), x ∈ p.spliceEntry a₀ j.1 2 j.2 →
      let ν := ((p.spliceFallback f a₀ target).policy seed).trajectoryRestart P j.1 x
      lo ≤ ∫⁻ z, G j z ∂ν ∧ ∫⁻ z, G j z ∂ν ≤ hi) :
    let E := {ω | (p.stopped tr).report ω = 1}
    let z := fun ω => G (p.spliceRestartIndex a₀ tr ω) (tr.trajectory ω)
    lo*μ E ≤ ∫⁻ ω in E, z ω ∂μ ∧ ∫⁻ ω in E, z ω ∂μ ≤ hi*μ E := by
  let E := p.spliceRestartSlice a₀ tr
  let z := fun ω => G (p.spliceRestartIndex a₀ tr ω) (tr.trajectory ω)
  let c := p.spliceFallback f a₀ target
  have hId (j : ℕ×A) : ∫⁻ ω in E j, z ω ∂μ =
      ∫⁻ ω in E j, ∫⁻ y, G j y ∂(c.policy seed).trajectoryRestart P j.1 (tr.atTime j.1 ω) ∂μ := by
    calc
      _ = ∫⁻ ω in E j, G j (tr.trajectory ω) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (p.measurableSet_spliceRestartSlice a₀ tr j) (μ := μ)] with ω hω
        dsimp only [z]
        rw [((p.mem_spliceRestartSlice a₀ tr ω j).mp hω).2]
      _ = _ := hLaw.setLIntegral_trajectory_restart j.1
        (p.measurableSet_spliceRestartSlice_history a₀ tr j) (hG j)
  have hEach (j : ℕ×A) :
      lo*μ (E j) ≤ ∫⁻ ω in E j, z ω ∂μ ∧ ∫⁻ ω in E j, z ω ∂μ ≤ hi*μ (E j) := by
    rw [hId]
    constructor
    · rw [← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (p.measurableSet_spliceRestartSlice a₀ tr j) (μ := μ)] with ω hω
      exact (h j (tr.atTime j.1 ω) hω).1
    · rw [← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (p.measurableSet_spliceRestartSlice a₀ tr j) (μ := μ)] with ω hω
      exact (h j (tr.atTime j.1 ω) hω).2
  dsimp only
  rw [← p.spliceRestart_iUnion a₀ tr, lintegral_iUnion
    (p.measurableSet_spliceRestartSlice a₀ tr) (p.spliceRestart_disjoint a₀ tr), measure_iUnion
      (p.spliceRestart_disjoint a₀ tr) (p.measurableSet_spliceRestartSlice a₀ tr),
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum fun j => (hEach j).1, tsum_le_tsum fun j => (hEach j).2⟩

end FiniteController

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
