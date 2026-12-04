module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CoreEpochRealization
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseAProbability

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {Ω : Type*} {R Y A : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace Y] [MeasurableSpace A] [Fintype A] [DecidableEq A]
    [MeasurableSingletonClass A]

namespace CausalPolicy

variable (p : CausalPolicy R Y A)

def scalarTapeReward (Z : A → Y → ℝ) (z : TubePath R Y) (j : ℕ) : ℝ :=
  Z (p.tubeAction z j) (z (j+1)).2

theorem measurable_scalarTapeReward (Z : A → Y → ℝ) (hZ : ∀ a, Measurable (Z a)) (j : ℕ) :
    Measurable (fun z => p.scalarTapeReward Z z j) := by
  have h : Measurable (Function.uncurry Z) := measurable_from_prod_countable_right hZ
  exact h.comp ((p.measurable_tubeAction j).prodMk
    (measurable_snd.comp (measurable_pi_apply (j+1))))

/-- A maximal reward crossing in the first N observations of a
restarted trajectory. -/
def rewardCrossing (Z : A → Y → ℝ) (N : ℕ) (d : ℝ) : Set (TubePath R Y) :=
  {z | ∃ n ≤ N, d < |∑ j ∈ Finset.range n, p.scalarTapeReward Z z j|}

theorem measurableSet_rewardCrossing (Z : A → Y → ℝ)
    (hZ : ∀ a, Measurable (Z a)) (N : ℕ) (d : ℝ) :
    MeasurableSet (p.rewardCrossing Z N d) := by
  have hEq : p.rewardCrossing Z N d = ⋃ n : Fin (N+1),
      {z | d < |∑ j ∈ Finset.range n.val, p.scalarTapeReward Z z j|} := by
    ext z
    simp only [rewardCrossing,mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨n,hn,h⟩
      exact ⟨⟨n,Nat.lt_succ_of_le hn⟩,h⟩
    · rintro ⟨n,h⟩
      exact ⟨n,Nat.le_of_lt_succ n.isLt,h⟩
  rw [hEq]
  apply MeasurableSet.iUnion
  intro n
  have hSum : Measurable (fun z => ∑ j ∈ Finset.range n.val,
      p.scalarTapeReward Z z j) :=
    Finset.measurable_fun_sum _ fun j _ => p.measurable_scalarTapeReward Z hZ j
  exact measurableSet_lt measurable_const (by simpa only [Real.norm_eq_abs] using hSum.norm)

theorem rewardCrossing_congr_next (q : CausalPolicy R Y A) (hNext : ∀ n z, p.next n z = q.next n z)
    (Z : A → Y → ℝ) (N : ℕ) (d : ℝ) :
    p.rewardCrossing Z N d = q.rewardCrossing Z N d := by
  simp only [rewardCrossing,scalarTapeReward,tubeAction,hNext]

theorem tape_rewardCrossing_le (P : Kernel A Y) [IsMarkovKernel P] (a₀ : A)
    (Z : A → Y → ℝ) (hZ : Measurable (Function.uncurry Z)) (N : ℕ) (t k d : ℝ)
    (ht : 0 < t) (hk : 0 ≤ k)
    (hpos : ∀ a, (∫⁻ v, ENNReal.ofReal (Real.exp (t*Z a v)) ∂P a) ≤ ENNReal.ofReal (Real.exp k))
    (hneg : ∀ a, (∫⁻ v, ENNReal.ofReal (Real.exp (-t*Z a v)) ∂P a) ≤ ENNReal.ofReal (Real.exp k)) :
    (p.tapeLaw P) (p.tapeTrace.trajectory ⁻¹' p.rewardCrossing Z N d) ≤
      ENNReal.ofReal (2*Real.exp (-t*d+k*(N:ℝ))) := by
  letI : IsProbabilityMeasure p.seed := p.seed_probability
  letI : IsProbabilityMeasure (p.tapeLaw P) := inferInstanceAs (IsProbabilityMeasure
    (p.seed.prod (Measure.infinitePi (fun i : A × ℕ => P i.1))))
  have hReward (z : R × (A × ℕ → Y)) (j : ℕ) :
      p.scalarTapeReward Z (p.tapeTrace.trajectory z) j =
        p.tapeTrace.sampledReward p Z j z := by
    simp only [scalarTapeReward,tubeAction,CausalTrace.trajectory,CausalTrace.sampledReward,
      p.tapeTrace.coherent]
  have hEq : p.tapeTrace.trajectory ⁻¹' p.rewardCrossing Z N d =
      {z | ∃ n ≤ N, d < |∑ j ∈ Finset.range n, p.tapeTrace.sampledReward p Z j z|} := by
    ext z
    simp only [mem_preimage,rewardCrossing,mem_setOf_eq,hReward]
  have hb := p.tapeTrace.causal_reward_absolute_crossing p P (p.tapeTrace_hasCausalLaw P a₀)
    hZ ht hk hpos hneg (y := d) N
  rw [hEq,← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hb

end CausalPolicy

namespace CausalTrace

/-- The same maximal bound applies conditionally after an actual
adaptively chosen entry time, with its exact entry probability factor. -/
theorem HasCausalLaw.stopped_reward_crossing_bound {tr : CausalTrace Ω R Y} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {policy : CausalPolicy R Y A} {P : Kernel A Y} [IsMarkovKernel P]
    (h : tr.HasCausalLaw μ policy P) (a₀ : A) (reference : Ω)
    (σ : Ω → ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | σ ω = n}))
    (Z : A → Y → ℝ) (hZ : Measurable (Function.uncurry Z)) (N : ℕ) (t k d : ℝ)
    (ht : 0 < t) (hk : 0 ≤ k)
    (hpos : ∀ a, (∫⁻ v, ENNReal.ofReal (Real.exp (t*Z a v)) ∂P a) ≤ ENNReal.ofReal (Real.exp k))
    (hneg : ∀ a, (∫⁻ v, ENNReal.ofReal (Real.exp (-t*Z a v)) ∂P a) ≤ ENNReal.ofReal (Real.exp k)) :
    μ (E ∩ {ω | ∃ n ≤ N, d < |∑ j ∈ Finset.range n,
        tr.sampledReward policy Z (σ ω+j) ω|}) ≤
      ENNReal.ofReal (2*Real.exp (-t*d+k*(N:ℝ)))*μ E := by
  let F (n : ℕ) := (policy.restartAt n (tr.atTime n reference)).rewardCrossing Z N d
  have hF (n : ℕ) : MeasurableSet (F n) :=
    (policy.restartAt n (tr.atTime n reference)).measurableSet_rewardCrossing Z
      (fun a => hZ.comp (measurable_const.prodMk measurable_id)) N d
  have hBound (n : ℕ) (ω : Ω) :
      (policy.restartAt n (tr.atTime n ω)).tapeLaw P
          ((policy.restartAt n (tr.atTime n ω)).tapeTrace.trajectory ⁻¹' F n) ≤
        ENNReal.ofReal (2*Real.exp (-t*d+k*(N:ℝ))) := by
    have he : F n = (policy.restartAt n (tr.atTime n ω)).rewardCrossing Z N d :=
      (policy.restartAt n (tr.atTime n reference)).rewardCrossing_congr_next
        (policy.restartAt n (tr.atTime n ω)) (fun _ _ => rfl) Z N d
    rw [he]
    exact (policy.restartAt n (tr.atTime n ω)).tape_rewardCrossing_le P a₀ Z
      hZ N t k d ht hk hpos hneg
  refine (measure_mono ?_).trans (h.stopped_tape_event_bound a₀ σ E hE F hF _ (fun ω _ => hBound (σ ω) ω))
  rintro ω ⟨hω,n,hn,hBig⟩
  refine ⟨hω,n,hn,?_⟩
  have he (j : ℕ) :
      (policy.restartAt (σ ω) (tr.atTime (σ ω) reference)).scalarTapeReward Z
        ((restartTrace (σ ω)).trajectory (tr.trajectory ω)) j =
        tr.sampledReward policy Z (σ ω+j) ω := by
    let inc : A → A → Y → ℝ := fun a _ => Z a
    change (policy.restartAt (σ ω) (tr.atTime (σ ω) reference)).tubeReward inc a₀
      ((restartTrace (σ ω)).trajectory (tr.trajectory ω)) j = _
    rw [tr.tubeReward_restart_eq]
    simp only [inc,coordinateIncrement,sampledReward,sampleAction,tr.coherent]
  simpa only [he] using hBig

end CausalTrace

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
