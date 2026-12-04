module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CleanupOvershoot
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedTapeLaw
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TapeEpoch

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

/-- The sum of crossing rewards before the first departure from a fixed
action. The entry level may be read from the initial history. -/
def oneActionCrossingSum {R Y : Type u} {A : Type*}
    (next : (n : ℕ) → CausalHistory R Y n → A) (a : A) (g : Y → ℝ)
    (level : R → ℝ) (N : ℕ) (w : (n : ℕ) → CausalHistory R Y n) : ℝ≥0∞ := by
  classical
  exact ∑ n ∈ Finset.range N, if ∀ k : Fin (n+1), next k (w k)=a then
    cleanupCrossingReward (fun k w => g (w (k+1)).2) (level (w 0)) n w else 0

theorem measurable_oneActionCrossingSum {R Y : Type u} {A : Type*}
    [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSingletonClass A]
    (next : (n : ℕ) → CausalHistory R Y n → A) (hNext : ∀ n, Measurable (next n))
    (a : A) (g : Y → ℝ) (hg : Measurable g) (level : R → ℝ) (hLevel : Measurable level) (N : ℕ) :
    Measurable (oneActionCrossingSum next a g level N) := by
  classical
  let X (k : ℕ) (w : (n : ℕ) → CausalHistory R Y n) := g (w (k+1)).2
  have hX k : Measurable (X k) := hg.comp (measurable_pi_apply (k+1)).snd
  have hEval : Measurable (fun w : (n : ℕ) → CausalHistory R Y n => w 0) :=
    measurable_pi_apply 0
  have hℓ : Measurable (fun w : (n : ℕ) → CausalHistory R Y n => level (w 0)) :=
    hLevel.comp hEval
  unfold oneActionCrossingSum
  apply Finset.measurable_fun_sum
  intro n _
  have hAction : MeasurableSet {w : (k : ℕ) → CausalHistory R Y k |
      ∀ k : Fin (n+1), next k (w k) = a} := by
    rw [show {w : (k : ℕ) → CausalHistory R Y k | ∀ k : Fin (n+1), next k (w k) = a} =
      ⋂ k : Fin (n+1), {w | next k (w k) = a} from by ext w; simp]
    exact MeasurableSet.iInter fun k =>
      (measurableSet_singleton _).preimage ((hNext k).comp (measurable_pi_apply k.val))
  apply Measurable.ite hAction _ measurable_const
  change Measurable (fun w => if epochWalk X n w < level (w 0) then
    ENNReal.ofReal (epochWalk X (n+1) w-level (w 0)) else 0)
  exact Measurable.ite (measurableSet_lt (epochWalk_measurable X hX n) hℓ)
    (((epochWalk_measurable X hX (n+1)).sub hℓ).ennreal_ofReal) measurable_const

namespace CausalPolicy

variable {R Y A : Type u} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
  [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]

private theorem tape_actionCount_eq_of_const (p : CausalPolicy R Y A) (z : R × (A × ℕ → Y))
    (a : A) (n : ℕ) (ha : ∀ k < n, p.tapeAction z k = a) :
    p.actionCount n (p.tapeHistory n z) a = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change p.actionCount n (p.tapeHistory n z) a + (if p.tapeAction z n = a then 1 else 0) = n+1
    rw [ih (fun k hk => ha k (Nat.lt_succ_of_lt hk)),if_pos (ha n (Nat.lt_succ_self _))]

theorem tapeObservation_eq_of_const (p : CausalPolicy R Y A) (z : R × (A × ℕ → Y))
    (a : A) (n : ℕ) (ha : ∀ k ≤ n, p.tapeAction z k = a) :
    p.tapeObservation z n = z.2 (a,n) := by
  change z.2 (p.tapeAction z n, p.actionCount n (p.tapeHistory n z) (p.tapeAction z n)) = _
  rw [ha n le_rfl,p.tape_actionCount_eq_of_const z a n (fun k hk => ha k hk.le)]

theorem oneActionCrossingSum_tape_bound (p : CausalPolicy R Y A) (z : R × (A × ℕ → Y))
    (a : A) (g : Y → ℝ) (level : R → ℝ) (N : ℕ) :
    oneActionCrossingSum p.next a g level N (p.tapeTrace.trajectory z) ≤
      ∑ n ∈ Finset.range N, cleanupCrossingReward (fun k (w : ℕ → Y) => g (w k))
        (level z.1) n (fun k => z.2 (a,k)) := by
  classical
  unfold oneActionCrossingSum
  apply Finset.sum_le_sum
  intro n _
  by_cases h : ∀ k : Fin (n+1), p.next k (p.tapeTrace.trajectory z k) = a
  · have hh : ∀ k ≤ n, p.tapeAction z k = a := fun k hk => h ⟨k,Nat.lt_succ_of_le hk⟩
    rw [if_pos h]
    have hObs (k : ℕ) (hk : k ≤ n) :
        g (p.tapeTrace.trajectory z (k+1)).2 = g (z.2 (a,k)) := by
      change g (p.tapeObservation z k) = _
      rw [p.tapeObservation_eq_of_const z a k (fun l hl => hh l (hl.trans hk))]
    have hSum (k : ℕ) (hk : k ≤ n+1) :
        epochWalk (fun k w => g (w (k+1)).2) k (p.tapeTrace.trajectory z) =
        epochWalk (fun k (w : ℕ → Y) => g (w k)) k (fun k => z.2 (a,k)) := by
      unfold epochWalk
      exact Finset.sum_congr rfl fun l hl => hObs l
        ((Finset.mem_range.mp hl).trans_le hk |> Nat.le_of_lt_succ)
    change (if epochWalk (fun k w => g (w (k+1)).2) n (p.tapeTrace.trajectory z) < level z.1 then
      ENNReal.ofReal (epochWalk (fun k w => g (w (k+1)).2) (n+1) (p.tapeTrace.trajectory z)-level z.1)
      else 0) ≤ _
    rw [hSum n (Nat.le_succ _),hSum (n+1) le_rfl]
    exact le_rfl
  · rw [if_neg h]
    exact zero_le

end CausalPolicy

/-- A product tape gives a uniform crossing bound for any real entry
level and any deterministic finite cap. The constant is independent of
the prior epoch history or the sampling policy. -/
theorem oneActionCrossingSum_product_bound {Y : Type*} [MeasurableSpace Y]
    (Q : Measure Y) [IsProbabilityMeasure Q] (g : Y → ℝ) (hg : Measurable g)
    (hExp : 0 ∈ interior (integrableExpSet g Q)) (hMean : 0 < ∫ y, g y ∂Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) (N : ℕ),
      ∫⁻ w, ∑ n ∈ Finset.range N, cleanupCrossingReward (fun k (w : ℕ → Y) => g (w k)) x n w
        ∂Measure.infinitePi (fun _ : ℕ => Q) ≤ ENNReal.ofReal C := by
  let ν := Measure.infinitePi (fun _ : ℕ => Q)
  let X (k : ℕ) (w : ℕ → Y) := g (w k)
  have hX (k : ℕ) : Measurable (X k) := hg.comp (measurable_pi_apply k)
  have hInd : iIndepFun X ν := iIndepFun_infinitePi (fun _ => hg)
  have hEval (k : ℕ) : IdentDistrib (X k) g ν Q := by
    refine ⟨(hX k).aemeasurable,hg.aemeasurable,?_⟩
    change ν.map (g ∘ fun ω : ℕ → Y => ω k) = Q.map g
    rw [← Measure.map_map hg (measurable_pi_apply k),Measure.infinitePi_map_eval]
  have he : integrableExpSet (X 0) ν = integrableExpSet g Q := by
    ext t
    change Integrable (fun ω => Real.exp (t*X 0 ω)) ν ↔ Integrable (fun y => Real.exp (t*g y)) Q
    exact ((hEval 0).comp ((measurable_const_mul t).exp)).integrable_iff
  obtain ⟨C,hC,hBound⟩ := cleanup_overshoot_uniform X hX hInd
    (fun k => (hEval k).trans (hEval 0).symm) (by simpa only [he] using hExp)
    (by rwa [(hEval 0).integral_eq])
  refine ⟨C,hC,fun x N => ?_⟩
  rw [lintegral_finsetSum]
  · exact hBound x N
  · intro n _
    exact Measurable.ite (measurableSet_lt (epochWalk_measurable X hX n) measurable_const)
      (((epochWalk_measurable X hX (n+1)).sub_const x).ennreal_ofReal) measurable_const

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.measurable_oneActionCrossingSum,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.tapeObservation_eq_of_const,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.oneActionCrossingSum_tape_bound,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.oneActionCrossingSum_product_bound]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
