module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CanonicalCoreModel
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.OutsideCoreBudget

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u

variable {Ω : Type*} {R Y A : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace Y] [MeasurableSpace A] [Fintype A] [DecidableEq A]
    [MeasurableSingletonClass A]

variable (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)

/-- One coordinate's total absolute displacement on actions outside the
basic support, up to the actual stopping time. -/
def outsideDisplacement (support : Finset A) (inc : A → A → Y → ℝ) (c : A)
    (τ : Ω → ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (τ ω), if tr.sampleAction policy k ω ∉ support then
    |tr.coordinateIncrement policy inc c k ω| else 0

theorem outsideDisplacement_nonneg (support : Finset A) (inc : A → A → Y → ℝ) (c : A)
    (τ : Ω → ℕ) (ω : Ω) : 0 ≤ tr.outsideDisplacement policy support inc c τ ω := by
  apply Finset.sum_nonneg
  intro k hk
  split <;> positivity

theorem measurable_outsideDisplacement (support : Finset A) (inc : A → A → Y → ℝ) (c : A)
    (hInc : ∀ a, Measurable (inc a c)) (τ : Ω → ℕ) (hτ : Measurable τ) :
    Measurable (tr.outsideDisplacement policy support inc c τ) := by
  apply measurable_stoppedSum hτ
  intro n
  have hA := (policy.next_measurable n).comp (tr.measurable_atTime n)
  have hR : Measurable (fun p : A × Y => inc p.1 c p.2) :=
    measurable_from_prod_countable_right hInc
  have hStep : Measurable (tr.coordinateIncrement policy inc c n) :=
    hR.comp (hA.prodMk (measurable_snd.comp (tr.measurable_atTime (n+1))))
  have hAbs : Measurable (fun ω => |tr.coordinateIncrement policy inc c n ω|) := by
    simpa only [Real.norm_eq_abs] using hStep.norm
  exact Measurable.ite (hA (Set.Finite.measurableSet support.finite_toSet).compl) hAbs measurable_const

/-- A stopped first-moment bound controls the external displacement,
even when the policy reacts to every past observation. -/
theorem HasCausalLaw.measure_outsideDisplacement_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Kernel A Y} [IsMarkovKernel P] (h : tr.HasCausalLaw μ policy P)
    (support : Finset A) (inc : A → A → Y → ℝ) (c : A)
    (hInc : ∀ a, Measurable (inc a c)) (M : ℝ≥0∞) (hM : M ≠ ∞)
    (hMom : ∀ a, (∫⁻ y, ‖inc a c y‖ₑ ∂P a) ≤ M)
    (τ : Ω → ℕ) (K : ℕ) (b : ℝ) (hb : 0 < b) :
    μ {ω | (((Finset.range (τ ω)).filter (fun k => tr.sampleAction policy k ω ∉ support)).card ≤ K) ∧
      b ≤ tr.outsideDisplacement policy support inc c τ ω} ≤ M*K/ENNReal.ofReal b := by
  let E (k : ℕ) : Set Ω := {ω | tr.sampleAction policy k ω ∉ support}
  have hE (k : ℕ) : MeasurableSet[tr.historySigma k] (E k) :=
    ((policy.next_measurable k).comp (comap_measurable (tr.atTime k)))
      (Set.Finite.measurableSet support.finite_toSet).compl
  have hZ : Measurable (Function.uncurry (fun a => inc a c)) :=
    measurable_from_prod_countable_right hInc
  have hTail := tr.stopped_selected_reward_tail_le policy P h hZ hM hMom E hE τ K
    (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top
  refine le_trans (measure_mono ?_) hTail
  intro ω hω
  refine ⟨?_,?_⟩
  · convert hω.1 using 2
    ext k
    simp only [Finset.mem_filter,E,mem_setOf_eq]
  have hB := ENNReal.ofReal_le_ofReal hω.2
  unfold outsideDisplacement at hB
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split <;> positivity)] at hB
  refine hB.trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
  by_cases he : tr.sampleAction policy n ω ∉ support
  · rw [if_pos he,Set.indicator_of_mem (show ω ∈ E n from he),Real.eNorm_eq_ofReal_abs]
    simp only [coordinateIncrement,sampledReward,sampleAction,tr.coherent]
  · rw [if_neg he,Set.indicator_of_notMem (show ω ∉ E n from he),ENNReal.ofReal_zero]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
