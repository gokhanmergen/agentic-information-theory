module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TraversalChronology
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PolicyRealization

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

theorem actionCost_congr_before {A : Type*} (s : A → ℝ) (w : A → A → ℝ) (a : A)
    {act other : ℕ → A} {n : ℕ} (h : ∀ k < n, act k = other k) :
    actionCost s w a act n = actionCost s w a other n := by
  apply Finset.sum_congr rfl
  intro k hk
  have hlt := Finset.mem_range.mp hk
  unfold stepCost
  by_cases h0 : k = 0
  · rw [h k hlt,ite_eq_left h0,ite_eq_left h0]
  · rw [h k hlt,ite_eq_right h0,ite_eq_right h0,h (k-1) (by omega)]

theorem actionCost_le_uniform {A : Type*} (s : A → ℝ) (w : A → A → ℝ) (a : A)
    (act : ℕ → A) (n : ℕ) {b : ℝ} (h : ∀ a a', s a' + w a a' ≤ b) :
    actionCost s w a act n ≤ n*b := by
  calc
    _ ≤ ∑ _ ∈ Finset.range n, b := Finset.sum_le_sum fun _ _ => h _ _
    _ = _ := by simp [nsmul_eq_mul]

/-- The list identity charges exactly one transition between the
completed traversal and the fresh batch. -/
theorem listedSchedule_cost_append {A : Type*} (s : A → ℝ) (w : A → A → ℝ)
    (a : A) (p q : List A) :
    actionCost s w a (listedSchedule a (p++q)) (p++q).length =
      actionCost s w a (listedSchedule a p) p.length +
      actionCost s w (p.getLastD a) (listedSchedule a q) q.length := by
  have hswitch (start : A) (r t : List A) :
      directedSwitchCost w start (r++t) =
        directedSwitchCost w start r + directedSwitchCost w (r.getLastD start) t := by
    induction r generalizing start with
    | nil => simp [directedSwitchCost]
    | cons b bs ih =>
      simp only [List.cons_append,directedSwitchCost,ih,List.getLastD_cons]
      rw [add_assoc]
  rw [listedSchedule_cost,listedSchedule_cost,listedSchedule_cost,List.map_append,List.sum_append,hswitch]
  ring

/-- Integrate a main-route cost and two exceptional costs explicitly
against their own probabilities. -/
theorem integral_cost_with_exceptions {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (a b c : ℝ)
    (h : ∀ᵐ ω ∂μ, f ω ≤ a + E.indicator (fun _ => b) ω + F.indicator (fun _ => c) ω) :
    (∫ ω, f ω ∂μ) ≤ a + b * μ.real E + c * μ.real F := by
  have hB : Integrable (E.indicator (fun _ => b)) μ := (integrable_const b).indicator hE
  have hC : Integrable (F.indicator (fun _ => c)) μ := (integrable_const c).indicator hF
  refine (integral_mono_ae hf (((integrable_const a).add hB).add hC) h).trans_eq ?_
  change (∫ ω, (a+E.indicator (fun _ => b) ω)+F.indicator (fun _ => c) ω ∂μ) = _
  have hsum₁ := integral_add (f := fun _ : Ω => a) (g := E.indicator (fun _ => b))
    (integrable_const a) hB
  have hsum₂ := integral_add (f := fun ω => a+E.indicator (fun _ => b) ω)
    (g := F.indicator (fun _ => c)) ((integrable_const a).add hB) hC
  rw [hsum₂,hsum₁,
    integral_indicator hE, integral_indicator hF, integral_const, integral_const,integral_const]
  simp [measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_comm]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
