module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroRootConverse

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace Y]

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y)

/-- One operational policy, on any measurable sample space, with an
adapted report and the actual observation law under every hypothesis. -/
structure OperationalTest where
  Outcomes : Type u
  Seed : Type u
  [outcomeMeasurable : MeasurableSpace Outcomes]
  [seedMeasurable : MeasurableSpace Seed]
  trace : CausalTrace Outcomes Seed Y
  policy : CausalPolicy Seed Y A
  stopped : StoppedPolicy trace
  law : H → Measure Outcomes
  [law_probability : ∀ i, IsProbabilityMeasure (law i)]
  causal : ∀ i, trace.HasCausalLaw (law i) policy (M.law i)

namespace OperationalTest

instance (T : M.OperationalTest) : MeasurableSpace T.Outcomes := T.outcomeMeasurable

instance (T : M.OperationalTest) : MeasurableSpace T.Seed := T.seedMeasurable

instance (T : M.OperationalTest) (i : H) : IsProbabilityMeasure (T.law i) :=
  T.law_probability i

variable {M} (T : M.OperationalTest)

def reliable (label : H → ℕ) (α : ℝ) : Prop :=
  ∀ i, (T.law i).real {ω | T.stopped.report ω ≠ label i} ≤ α

def integrableCost (a : A) (L : ℝ) : Prop :=
  ∀ i, Integrable (M.normalizedCost T.trace T.policy T.stopped a L) (T.law i)

def cost (a : A) (L : ℝ) : ℝ :=
  M.bayesianCost T.trace T.policy T.stopped a L id T.law

theorem cost_nonneg (a : A) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ T.cost a L := by
  unfold cost bayesianCost
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (M.priorPositive i).le
      (integral_nonneg (M.normalizedCost_nonneg T.trace T.policy T.stopped a L hL))

end OperationalTest

/-- The finite expected costs of all reliable causal stopping strategies.
With strictly positive confidence scale and sampling prices, infinite
cost candidates cannot improve the optimum. -/
def feasibleCosts (a : A) (label : H → ℕ) (α : ℝ) : Set ℝ :=
  {c | ∃ T : M.OperationalTest, T.reliable label α ∧
    T.integrableCost a (Real.log (1/α)) ∧ T.cost a (Real.log (1/α)) = c}

def normalizedOptimum (a : A) (label : H → ℕ) (α : ℝ) : ℝ :=
  sInf (M.feasibleCosts a label α)

theorem feasibleCosts_bddBelow (a : A) (label : H → ℕ) {α : ℝ} (hα : 0 < α)
    (ha : α ≤ 1) : BddBelow (M.feasibleCosts a label α) := by
  have hL : 0 ≤ Real.log (1/α) :=
    Real.log_nonneg ((le_div_iff₀ hα).mpr (by simpa using ha))
  refine ⟨0,?_⟩
  rintro c ⟨T,_,_,rfl⟩
  exact T.cost_nonneg a hL

/-- The operational converse plus a reliable near-optimal traversal
imply the stated limit of the infimum. -/
theorem macroscopic_limit_of_achievability (a : A) (label : H → ℕ)
    (hLabel : Function.Injective label)
    (hUpper : ∀ e > (0:ℝ), ∀ᶠ α : ℝ in 𝓝[>] (0:ℝ),
      ∃ c ∈ M.feasibleCosts a label α, c ≤ M.macroTreeValue a + e) :
    Tendsto (M.normalizedOptimum a label) (𝓝[>] (0:ℝ)) (𝓝 (M.macroTreeValue a)) := by
  have hα₀ : ∀ᶠ α : ℝ in 𝓝[>] (0:ℝ), 0 < α := self_mem_nhdsWithin
  have hα₁ : ∀ᶠ α : ℝ in 𝓝[>] (0:ℝ), α ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      (mem_of_superset (Iio_mem_nhds zero_lt_one) fun _ h => h.le)
  rw [tendsto_order]
  constructor
  · intro l hl
    let e := (M.macroTreeValue a-l)/2
    have he : 0 < e := by dsimp [e]; linarith
    filter_upwards [hUpper e he,M.macroscopic_lower_at_small_error a label hLabel he] with α hA hB
    obtain ⟨c,hc,_⟩ := hA
    have hBound : M.macroTreeValue a - e ≤ M.normalizedOptimum a label α := by
      apply le_csInf ⟨c,hc⟩
      rintro x ⟨T,hRel,hInt,rfl⟩
      exact hB T.trace T.policy T.stopped T.law T.causal hInt hRel
    linarith only [hBound,hl,show e = (M.macroTreeValue a-l)/2 from rfl]
  · intro r hr
    let e := (r-M.macroTreeValue a)/2
    have he : 0 < e := by dsimp [e]; linarith
    filter_upwards [hUpper e he,hα₀,hα₁] with α hA h₀ h₁
    obtain ⟨c,hc,hcBound⟩ := hA
    have hInf : M.normalizedOptimum a label α ≤ c :=
      csInf_le (M.feasibleCosts_bddBelow a label h₀ h₁) hc
    linarith only [hInf,hcBound,hr,show e = (r-M.macroTreeValue a)/2 from rfl]

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
