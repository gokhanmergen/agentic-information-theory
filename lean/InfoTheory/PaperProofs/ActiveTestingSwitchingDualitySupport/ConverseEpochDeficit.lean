module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.EpochSwitchCost
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.WeightedDeficit

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {Ω A : Type*} [Fintype A] [DecidableEq A]

namespace CausalTrace.VirtualEpochs

variable [MeasurableSpace Ω]

/-- On a good path, either K successive core transitions occur, or the
terminal core coordinate remains at least the last deterministic floor. -/
theorem converse_terminal_or_live (C : Finset A) (act : ℕ → Ω → A) (τ : Ω → ℕ)
    (ω : Ω) (K : ℕ) (U : ℕ → ℝ) (m : ℕ → ℝ) (hm : Antitone m)
    (hInit : m 0 ≤ U (clock C act τ 0 ω))
    (hStep : ∀ e < K, clock C act τ e ω < τ ω →
      m e ≤ U (clock C act τ e ω) → m (e+1) ≤ U (clock C act τ (e+1) ω)) :
    clock C act τ K ω < τ ω ∨ m K ≤ U (τ ω) := by
  have hInv : ∀ e ≤ K, m e ≤ U (clock C act τ e ω) := by
    intro e
    induction e with
    | zero => exact fun _ => hInit
    | succ e ih =>
      intro he
      have hin := ih (Nat.le_of_succ_le he)
      by_cases h : clock C act τ e ω < τ ω
      · exact hStep e (Nat.lt_of_succ_le he) h hin
      · have hAt : clock C act τ e ω = τ ω :=
          le_antisymm (clock_le C act τ ω e) (le_of_not_gt h)
        have hNext : clock C act τ (e+1) ω = τ ω :=
          le_antisymm (clock_le C act τ ω (e+1))
            (by have hNext := clock_monotone C act τ ω (Nat.le_succ e); simpa only [hAt] using hNext)
        rw [hNext]
        rw [hAt] at hin
        exact (hm (Nat.le_succ e)).trans hin
  by_cases h : clock C act τ K ω < τ ω
  · exact Or.inl h
  · refine Or.inr ?_
    have hAt : clock C act τ K ω = τ ω :=
      le_antisymm (clock_le C act τ ω K) (le_of_not_gt h)
    simpa only [hAt] using hInv K le_rfl

/-- The three mechanisms in the converse provide the same order of
pathwise deficit. The estimator is the actual chronological switching
charge plus the penalties used in the weighted deficit inequality. -/
theorem converse_epoch_deficit_pathwise (C : Finset A) (act : ℕ → Ω → A) (τ : Ω → ℕ)
    (ω : Ω) (K : ℕ) (w : A → A → ℝ) (h₀ : ∀ a b, 0 ≤ w a b)
    (hTriangle : ∀ a b c, w a c ≤ w a b+w b c) (a₀ : A)
    (V Z : ℝ) (hV : 0 ≤ V) (hZ : 0 ≤ Z) (U : ℕ → ℝ) (m : ℕ → ℝ)
    (hm : Antitone m) (hFinal : m K ≤ U (τ ω) →
      minimumCycleMean (fun a b : C => w a.val b.val) * K ≤ Z)
    (hGood :
      minimumCycleMean (fun a b : C => w a.val b.val) * K ≤ V ∨
      (m 0 ≤ U (clock C act τ 0 ω) ∧
        ∀ e < K, clock C act τ e ω < τ ω →
          m e ≤ U (clock C act τ e ω) → m (e+1) ≤ U (clock C act τ (e+1) ω)))
    (hMean : 0 ≤ minimumCycleMean (fun a b : C => w a.val b.val)) :
    minimumCycleMean (fun a b : C => w a.val b.val) * ((K : ℝ)-C.card) ≤
      (∑ n ∈ Finset.range (τ ω), w (if n=0 then a₀ else act (n-1) ω) (act n ω)) + V + Z := by
  let W := ∑ n ∈ Finset.range (τ ω), w (if n=0 then a₀ else act (n-1) ω) (act n ω)
  let cyc := minimumCycleMean (fun a b : C => w a.val b.val)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => h₀ _ _
  have hBase : cyc*((K : ℝ)-C.card) ≤ cyc*K :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) hMean
  change cyc*((K : ℝ)-C.card) ≤ W+V+Z
  rcases hGood with h | ⟨hInit,hStep⟩
  · exact hBase.trans (by linarith only [h,hW,hZ])
  rcases converse_terminal_or_live C act τ ω K U m hm hInit hStep with h | h
  · exact (clock_switch_cost_lower C act τ ω K h w h₀ hTriangle a₀).trans
      (by linarith only [hV,hZ])
  · exact hBase.trans (by linarith only [hFinal h,hW,hV])

end CausalTrace.VirtualEpochs

/-- Integrating a deficit lower bound on the good event yields the
probability-weighted lower bound, including when its threshold is negative. -/
theorem good_event_deficit_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (G : Set Ω) (hG : MeasurableSet G) (X : Ω → ℝ)
    (hX : Integrable X μ) (hX₀ : ∀ᵐ ω ∂μ, 0 ≤ X ω) (b : ℝ)
    (hB : ∀ ω ∈ G, b ≤ X ω) :
    μ.real G * b ≤ ∫ ω, X ω ∂μ := by
  have hBound : ∀ᵐ ω ∂μ, G.indicator (fun _ => b) ω ≤ X ω := by
    filter_upwards [hX₀] with ω hω
    by_cases h : ω ∈ G
    · simpa [h] using hB ω h
    · simpa [h] using hω
  have h := integral_mono_ae ((integrable_const b).indicator hG) hX hBound
  simpa [integral_indicator hG,setIntegral_const,smul_eq_mul] using h

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
