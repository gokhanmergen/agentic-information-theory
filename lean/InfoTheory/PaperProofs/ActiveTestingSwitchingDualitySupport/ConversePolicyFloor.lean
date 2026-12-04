module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConverseEpochProbability
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConverseEpochDeficit

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u

variable {Ω : Type*} {R Y A : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace Y] [MeasurableSpace A] [Fintype A] [DecidableEq A]
    [MeasurableSingletonClass A]

variable (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)

/-- Join the stopped-epoch tests to the chronological switching bound.
The two alternatives on an external-budget success event are a large
outside-action charge or small displacement of every core coordinate. -/
theorem converse_policy_floor {μ : Measure Ω} [IsProbabilityMeasure μ]
    (support core : Finset A) (hCore : core.Nonempty) (inc : A → A → Y → ℝ)
    (hInc : ∀ a c, Measurable (inc a c)) (initial : A → ℝ)
    (τ : Ω → ℕ) (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n})
    (K : ℕ) (m : ℕ → ℝ) (hm : Antitone m) (b : ℝ)
    (E Gsmall Gbudget : Set Ω) (hE : MeasurableSet E) (hSmall : MeasurableSet Gsmall)
    (hBudget : MeasurableSet Gbudget) (δ₀ pOut : ℝ)
    (hErr : μ.real Eᶜ ≤ δ₀) (hOut : μ.real Gbudgetᶜ ≤ pOut)
    (p : ℕ → ℝ)
    (hDrop : ∀ e < K, μ.real (tr.coreEpochDrop policy core hCore inc initial τ e
      (m e) (m (e+1)) Gsmall) ≤ p e)
    (a₀ : A) (w : A → A → ℝ) (hW : ∀ a b, 0 ≤ w a b)
    (hTriangle : ∀ a b c, w a c ≤ w a b+w b c)
    (V Z : Ω → ℝ) (hV : ∀ ω, 0 ≤ V ω) (hZ : ∀ ω, 0 ≤ Z ω)
    (hI : Integrable (fun ω => tr.stoppedSwitchCost policy a₀ w τ ω + V ω + Z ω) μ)
    (hMean : 0 ≤ minimumCycleMean (fun a b : core => w a.val b.val))
    (hInit : ∃ c ∈ core, m 0 + b ≤ |initial c|)
    (hPeeled : ∀ ω ∈ Gsmall, ∀ n < τ ω, tr.sampleAction policy n ω ∈ support →
      tr.sampleAction policy n ω ∉ core → ∀ c ∈ core, tr.coordinateIncrement policy inc c n ω = 0)
    (hDisp : ∀ ω ∈ Gsmall, ∀ c ∈ core, tr.outsideDisplacement policy support inc c τ ω ≤ b)
    (hLarge : ∀ ω ∈ Gbudget, ω ∉ Gsmall →
      minimumCycleMean (fun a b : core => w a.val b.val) * K ≤ V ω)
    (hTerm : ∀ ω ∈ E, m K ≤ tr.corePotential policy core hCore inc initial (τ ω) ω →
      minimumCycleMean (fun a b : core => w a.val b.val) * K ≤ Z ω)
    (hBase : 0 ≤ minimumCycleMean (fun a b : core => w a.val b.val)*((K:ℝ)-core.card)) :
    (1-(δ₀+pOut+∑ e ∈ Finset.range K, p e)) *
        (minimumCycleMean (fun a b : core => w a.val b.val)*((K:ℝ)-core.card)) ≤
      ∫ ω, tr.stoppedSwitchCost policy a₀ w τ ω + V ω + Z ω ∂μ := by
  let F e := tr.coreEpochDrop policy core hCore inc initial τ e (m e) (m (e+1)) Gsmall
  let Bad := ⋃ e ∈ Finset.range K, F e
  have hBad : MeasurableSet Bad :=
    (Finset.range K).measurableSet_biUnion (fun e _ =>
      tr.measurableSet_coreEpochDrop policy core hCore inc hInc initial τ hτ e (m e) (m (e+1)) Gsmall hSmall)
  have hBadBound : μ.real Bad ≤ ∑ e ∈ Finset.range K, p e :=
    (measureReal_biUnion_finset_le _ F).trans (Finset.sum_le_sum fun e he => hDrop e (Finset.mem_range.mp he))
  let G := (E ∩ Gbudget) ∩ Badᶜ
  have hG : MeasurableSet G := (hE.inter hBudget).inter hBad.compl
  have hG' : μ.real Gᶜ ≤ δ₀+pOut+∑ e ∈ Finset.range K, p e := by
    change μ.real (((E ∩ Gbudget) ∩ Badᶜ)ᶜ) ≤ _
    rw [compl_inter,compl_inter,compl_compl]
    exact (measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add hErr hOut)) hBadBound)
  have hMass : 1-(δ₀+pOut+∑ e ∈ Finset.range K, p e) ≤ μ.real G := by
    rw [measureReal_compl hG,probReal_univ] at hG'
    linarith
  refine (mul_le_mul_of_nonneg_right hMass hBase).trans
    (good_event_deficit_integral G hG _ hI (ae_of_all μ fun ω => ?_) _ ?_)
  · apply add_nonneg (add_nonneg ?_ (hV ω)) (hZ ω)
    unfold stoppedSwitchCost stoppedSum
    exact Finset.sum_nonneg fun _ _ => hW _ _
  · rintro ω ⟨⟨hωE,hωBudget⟩,hωGood⟩
    let U n := tr.corePotential policy core hCore inc initial n ω
    apply VirtualEpochs.converse_epoch_deficit_pathwise core (tr.sampleAction policy) τ ω K
      w hW hTriangle a₀ (V ω) (Z ω) (hV ω) (hZ ω) U m hm (hTerm ω hωE) _ hMean
    by_cases hs : ω ∈ Gsmall
    · right
      constructor
      · obtain ⟨c,hc,hc'⟩ := hInit
        apply (tr.le_corePotential_iff policy core hCore inc initial _ ω _).mpr
        refine ⟨c,hc,?_⟩
        have hcBound := tr.abs_initial_sub_outside_le_at_core_entry policy support core inc initial τ ω c hc
          (fun n hn hS hC => hPeeled ω hs n hn hS hC c hc)
        linarith [hDisp ω hs c hc]
      · intro e he hLive hLarge
        apply le_of_not_gt
        intro hDrop'
        have hEntry : ω ∈ tr.coreEpochEntry policy core inc initial τ e (m e) :=
          ⟨hLive,(tr.le_corePotential_iff policy core hCore inc initial _ ω _).mp hLarge⟩
        have hF : ω ∈ F e := ⟨⟨hs,hEntry⟩,hDrop'.le⟩
        exact hωGood (mem_iUnion₂.mpr ⟨e,Finset.mem_range.mpr he,hF⟩)
    · exact Or.inl (hLarge ω hωBudget hs)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
