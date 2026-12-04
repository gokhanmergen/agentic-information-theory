module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConverseEpochGood
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConverseOutsideBudget
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroContinuationBudgets

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u

variable {Ω : Type*} {R Y A : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace Y] [MeasurableSpace A] [Fintype A] [DecidableEq A]
    [MeasurableSingletonClass A]

variable (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)

def corePotential (core : Finset A) (hCore : core.Nonempty)
    (inc : A → A → Y → ℝ) (initial : A → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  core.sup' hCore (fun c => |policy.coordinateHistory inc initial n (tr.atTime n ω) c|)

theorem le_corePotential_iff (core : Finset A) (hCore : core.Nonempty)
    (inc : A → A → Y → ℝ) (initial : A → ℝ) (n : ℕ) (ω : Ω) (b : ℝ) :
    b ≤ tr.corePotential policy core hCore inc initial n ω ↔
      ∃ c ∈ core, b ≤ |policy.coordinateHistory inc initial n (tr.atTime n ω) c| :=
  Finset.le_sup'_iff hCore

theorem corePotential_le_iff (core : Finset A) (hCore : core.Nonempty)
    (inc : A → A → Y → ℝ) (initial : A → ℝ) (n : ℕ) (ω : Ω) (b : ℝ) :
    tr.corePotential policy core hCore inc initial n ω ≤ b ↔
      ∀ c ∈ core, |policy.coordinateHistory inc initial n (tr.atTime n ω) c| ≤ b :=
  Finset.sup'_le_iff hCore _

theorem measurableSet_corePotential_le (core : Finset A) (hCore : core.Nonempty)
    (inc : A → A → Y → ℝ) (hInc : ∀ a c, Measurable (inc a c))
    (initial : A → ℝ) (σ : Ω → ℕ) (hσ : Measurable σ) (b : ℝ) :
    MeasurableSet {ω | tr.corePotential policy core hCore inc initial (σ ω) ω ≤ b} := by
  have hRewrite : {ω | tr.corePotential policy core hCore inc initial (σ ω) ω ≤ b} =
      ⋂ c : core, {ω | |policy.coordinateHistory inc initial (σ ω) (tr.atTime (σ ω) ω) c.val| ≤ b} := by
    ext ω
    simp only [mem_setOf_eq,mem_iInter,Subtype.forall]
    exact tr.corePotential_le_iff policy core hCore inc initial (σ ω) ω b
  rw [hRewrite]
  apply MeasurableSet.iInter
  intro c
  have hm := measurable_indexed σ hσ _ fun n =>
    (policy.measurable_coordinateHistory inc hInc initial c n).comp (tr.measurable_atTime n)
  have hAbs : Measurable (fun ω => |policy.coordinateHistory inc initial (σ ω) (tr.atTime (σ ω) ω) c.val|) := by
    simpa only [Real.norm_eq_abs,Function.comp_apply] using hm.norm
  exact measurableSet_le hAbs measurable_const

/-- Before the first core observation the only possible change of a
surviving coordinate is the external-action displacement. -/
theorem abs_initial_sub_outside_le_at_core_entry
    (support core : Finset A) (inc : A → A → Y → ℝ) (initial : A → ℝ)
    (τ : Ω → ℕ) (ω : Ω) (c : A) (hc : c ∈ core)
    (hPeeled : ∀ k, k < τ ω → tr.sampleAction policy k ω ∈ support →
      tr.sampleAction policy k ω ∉ core → tr.coordinateIncrement policy inc c k ω = 0) :
    let n := VirtualEpochs.clock core (tr.sampleAction policy) τ 0 ω
    |initial c| - tr.outsideDisplacement policy support inc c τ ω ≤
      |policy.coordinateHistory inc initial n (tr.atTime n ω) c| := by
  let n := VirtualEpochs.initialTime core (tr.sampleAction policy) τ ω
  have hn : n ≤ τ ω := VirtualEpochs.initialTime_le core (tr.sampleAction policy) τ ω
  let θ (k : ℕ) := policy.coordinateHistory inc initial k (tr.atTime k ω) c
  have hEq (t : ℕ) : θ t = initial c + ∑ j ∈ Finset.range t,
      tr.coordinateIncrement policy inc c j ω := by
    induction t with
    | zero => simp [θ,CausalPolicy.coordinateHistory]
    | succ t ih =>
      change policy.coordinateHistory inc initial t (tr.atTime (t+1) ω).1 c +
        inc (policy.next t (tr.atTime (t+1) ω).1) c (tr.atTime (t+1) ω).2 = _
      rw [tr.coherent,Finset.sum_range_succ,← add_assoc]
      change θ t + tr.coordinateIncrement policy inc c t ω = _
      rw [ih]
  change |initial c| - tr.outsideDisplacement policy support inc c τ ω ≤ |θ n|
  rw [hEq n]
  let F k := tr.coordinateIncrement policy inc c k ω
  have hBound : |∑ k ∈ Finset.range n, F k| ≤ tr.outsideDisplacement policy support inc c τ ω := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      (∑ k ∈ Finset.range n, |F k|) = ∑ k ∈ Finset.range n,
          if tr.sampleAction policy k ω ∉ support then |F k| else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        by_cases h : tr.sampleAction policy k ω ∈ support
        · have hk' := Finset.mem_range.mp hk
          have hNot := VirtualEpochs.initialTime_before core (tr.sampleAction policy) τ ω hk'
          simp [h,F,hPeeled k (hk'.trans_le hn) h hNot]
        · simp [h]
      _ ≤ tr.outsideDisplacement policy support inc c τ ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
          (fun k _ _ => by split <;> positivity)
  linarith [abs_sub_abs_le_abs_sub (initial c) (initial c + ∑ k ∈ Finset.range n, F k),
    show |initial c - (initial c + ∑ k ∈ Finset.range n, F k)| =
      |∑ k ∈ Finset.range n, F k| by rw [show initial c - (initial c + ∑ k ∈ Finset.range n, F k) =
        -(∑ k ∈ Finset.range n, F k) by ring,abs_neg]]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
