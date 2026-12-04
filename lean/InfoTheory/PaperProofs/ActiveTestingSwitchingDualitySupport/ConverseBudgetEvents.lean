module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConverseOutsideBudget
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroContinuationBudgets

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

theorem stoppedOutsideCount_eq_card (support : Finset A) (τ : Ω → ℕ) (ω : Ω) :
    tr.stoppedOutsideCount policy support τ ω =
      (((Finset.range (τ ω)).filter fun n => tr.sampleAction policy n ω ∉ support).card : ℝ) := by
  rw [stoppedOutsideCount,stoppedSum,Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro n hn
  by_cases ha : tr.sampleAction policy n ω ∈ support <;> simp [ha]

theorem measurable_stoppedOutsideCount (support : Finset A) (τ : Ω → ℕ) (hτ : Measurable τ) :
    Measurable (tr.stoppedOutsideCount policy support τ) := by
  apply measurable_stoppedSum hτ
  intro n
  have ha := (policy.next_measurable n).comp (tr.measurable_atTime n)
  exact Measurable.ite (ha support.finite_toSet.measurableSet) measurable_const measurable_const

/-- A condition on a single draw from a peeled action transfers to
all adaptive sampling times, simultaneously in the surviving coordinates. -/
theorem HasCausalLaw.ae_peeled_coordinates_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : Kernel A Y} [IsMarkovKernel P] (h : tr.HasCausalLaw μ policy P)
    (support core : Finset A) (inc : A → A → Y → ℝ)
    (hInc : ∀ a c, Measurable (inc a c))
    (hPeeled : ∀ a ∈ support, a ∉ core → ∀ c ∈ core, ∀ᵐ y ∂P a, inc a c y = 0) :
    ∀ᵐ ω ∂μ, ∀ n, tr.sampleAction policy n ω ∈ support →
      tr.sampleAction policy n ω ∉ core →
      ∀ c ∈ core, tr.coordinateIncrement policy inc c n ω = 0 := by
  let E (z : A × Y) := z.1 ∈ support → z.1 ∉ core → ∀ c ∈ core, inc z.1 c z.2 = 0
  have hEe : {z | E z} =
      (Prod.fst ⁻¹' (support : Set A))ᶜ ∪ (Prod.fst ⁻¹' (core : Set A)) ∪
        ⋂ c : core, {z : A × Y | inc z.1 c.val z.2 = 0} := by
    ext z
    simp only [E,mem_setOf_eq,mem_union,mem_compl_iff,mem_preimage,Finset.mem_coe,mem_iInter,
      Subtype.forall]
    tauto
  have hEm : MeasurableSet {z | E z} := by
    rw [hEe]
    refine ((measurable_fst support.finite_toSet.measurableSet).compl.union
      (measurable_fst core.finite_toSet.measurableSet)).union (MeasurableSet.iInter fun c => ?_)
    exact (measurable_from_prod_countable_right (fun a => hInc a c.val)) (measurableSet_singleton 0)
  have hKernel (a : A) : ∀ᵐ y ∂P a, E (a,y) := by
    by_cases hs : a ∈ support
    · by_cases hc : a ∈ core
      · exact ae_of_all _ fun _ h₁ h₂ => (h₂ hc).elim
      · filter_upwards [ae_all_iff.mpr (fun c : core => hPeeled a hs hc c c.property)] with y hy
        exact fun _ _ c hC => hy ⟨c,hC⟩
    · exact ae_of_all _ fun _ h₁ => (hs h₁).elim
  exact h.sample_constraint_ae E hEm hKernel

/-- The union of outside-budget violations over the core coordinates
costs at most their summed first-moment bounds. -/
theorem HasCausalLaw.outside_budget_events {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Kernel A Y} [IsMarkovKernel P] (h : tr.HasCausalLaw μ policy P)
    (support core : Finset A) (inc : A → A → Y → ℝ) (hInc : ∀ a c, Measurable (inc a c))
    (M : ℝ≥0∞) (hM : M ≠ ∞)
    (hMom : ∀ a c, c ∈ core → (∫⁻ y, ‖inc a c y‖ₑ ∂P a) ≤ M)
    (τ : Ω → ℕ) (hτ : Measurable τ) (K : ℕ) (b : ℝ) (hb : 0 < b)
    (Peeled : Set Ω) (hPeeled : MeasurableSet Peeled) (hFull : μ.real Peeledᶜ = 0) :
    ∃ Gsmall Gbudget : Set Ω, MeasurableSet Gsmall ∧ MeasurableSet Gbudget ∧
      Gsmall ⊆ Peeled ∧ (∀ ω ∈ Gsmall, ∀ c ∈ core, tr.outsideDisplacement policy support inc c τ ω ≤ b) ∧
      (∀ ω ∈ Gbudget, ω ∉ Gsmall → (K:ℝ) < tr.stoppedOutsideCount policy support τ ω) ∧
      μ.real Gbudgetᶜ ≤ core.card * (M.toReal*K/b) := by
  let S := ⋂ c : core, {ω | tr.outsideDisplacement policy support inc c τ ω ≤ b}
  let B := {ω | (K:ℝ) < tr.stoppedOutsideCount policy support τ ω}
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const (tr.measurable_stoppedOutsideCount policy support τ hτ)
  have hS : MeasurableSet S :=
    MeasurableSet.iInter fun c => measurableSet_le
      (tr.measurable_outsideDisplacement policy support inc c (fun a => hInc a c) τ hτ) measurable_const
  refine ⟨Peeled ∩ S,Peeled ∩ (B ∪ S),hPeeled.inter hS,hPeeled.inter (hB.union hS),
    inter_subset_left,?_,?_,?_⟩
  · intro ω hω c hc
    exact mem_iInter.mp hω.2 ⟨c,hc⟩
  · rintro ω ⟨hP,hω⟩ hNot
    exact hω.resolve_right (fun hs => hNot ⟨hP,hs⟩)
  · let F (c : core) := {ω | (tr.stoppedOutsideCount policy support τ ω ≤ K) ∧
        b < tr.outsideDisplacement policy support inc c.val τ ω}
    have hIncl : (Peeled ∩ (B ∪ S))ᶜ ⊆ Peeledᶜ ∪ ⋃ c : core, F c := by
      intro ω hω
      by_cases hp : ω ∈ Peeled
      · right
        have hN : ω ∉ B ∪ S := fun hh => hω ⟨hp,hh⟩
        have hnB : ¬ (K:ℝ) < tr.stoppedOutsideCount policy support τ ω :=
          fun hh => hN (Or.inl hh)
        have hnS : ω ∉ S := fun hh => hN (Or.inr hh)
        simp only [S,mem_iInter,mem_setOf_eq,not_forall,not_le] at hnS
        obtain ⟨c,hc⟩ := hnS
        exact mem_iUnion.mpr ⟨c,le_of_not_gt hnB,hc⟩
      · exact Or.inl hp
    have hOne (c : core) : μ.real (F c) ≤ M.toReal*K/b := by
      have hBound := HasCausalLaw.measure_outsideDisplacement_le tr policy h support inc c.val
        (fun a => hInc a c.val) M hM (fun a => hMom a c c.property) τ K b hb
      have hIncl' : F c ⊆ {ω | (((Finset.range (τ ω)).filter
          (fun k => tr.sampleAction policy k ω ∉ support)).card ≤ K) ∧
          b ≤ tr.outsideDisplacement policy support inc c.val τ ω} := by
        intro ω hω
        refine ⟨?_,hω.2.le⟩
        have hc := hω.1
        rw [tr.stoppedOutsideCount_eq_card policy support τ ω] at hc
        exact_mod_cast hc
      have g := (measure_mono hIncl').trans hBound
      have hTop : M*K/ENNReal.ofReal b ≠ ∞ :=
        ENNReal.div_ne_top (ENNReal.mul_ne_top hM (by simp)) (ENNReal.ofReal_pos.mpr hb).ne'
      have hr := ENNReal.toReal_mono hTop g
      simpa [Measure.real,ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_ofReal hb.le] using hr
    calc
      μ.real (Peeled ∩ (B ∪ S))ᶜ ≤ μ.real (Peeledᶜ ∪ ⋃ c : core, F c) := measureReal_mono hIncl
      _ ≤ μ.real Peeledᶜ + μ.real (⋃ c : core, F c) := measureReal_union_le _ _
      _ ≤ _ := by
        rw [hFull,zero_add]
        refine (measureReal_iUnion_fintype_le F).trans ((Finset.sum_le_sum fun c _ => hOne c).trans ?_)
        simp [Fintype.card_coe,nsmul_eq_mul]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
