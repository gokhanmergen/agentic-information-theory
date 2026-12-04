module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TapeTransverseEpoch

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {R Y A : Type u} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]

/-- The one-epoch event in all coordinates. Pulls in the support other
than the active action must leave the tested coordinates unchanged.
Pulls outside the support can move each coordinate by total absolute
displacement at most b. -/
def coreEpochTube (policy : CausalPolicy R Y A) (support core : Finset A) (a : A)
    (inc : A → A → Y → ℝ) (x : A → ℝ) (τ : (R × (A × ℕ → Y)) → ℕ) (d b : ℝ) :
    Set (R × (A × ℕ → Y)) :=
  {z | (∀ k < τ z, policy.tapeAction z k ∈ support → policy.tapeAction z k ≠ a →
      ∀ c ∈ core, inc (policy.tapeAction z k) c (policy.tapeObservation z k) = 0) ∧
    ∀ c ∈ core,
      |x c + ∑ k ∈ Finset.range (τ z), inc (policy.tapeAction z k) c (policy.tapeObservation z k)| ≤ d ∧
      (∑ k ∈ Finset.range (τ z), if policy.tapeAction z k ∉ support then
        |inc (policy.tapeAction z k) c (policy.tapeObservation z k)| else 0) ≤ b}

/-- Projecting the coordinate tube onto the active action and any core
coordinate gives the paired hitting test with the outside displacement. -/
theorem coreEpochTube_subset_pair (policy : CausalPolicy R Y A) (support core : Finset A)
    (a c : A) (ha : a ∈ support) (hac : a ∈ core) (hc : c ∈ core)
    (inc : A → A → Y → ℝ) (x : A → ℝ) (τ : (R × (A × ℕ → Y)) → ℕ) (d b : ℝ) :
    policy.coreEpochTube support core a inc x τ d b ⊆
      oneEpochHit (epochWalk fun k z => inc a a (z.2 (a,k))+1)
        (epochWalk fun k z => inc a c (z.2 (a,k))) (x a) (x c) (d+b) := by
  classical
  let pair (w : A) (y : Y) := (inc w a y, inc w c y)
  let g (y : Y) := (inc a a y+1,inc a c y)
  have hPair : ∀ y, pair a y = ((g y).1-1,(g y).2) := by intro y; simp [pair,g]
  exact policy.tape_virtual_epoch_subset_hit a (support : Set A) ha g pair hPair τ _
    (x a) (x c) d b
    (fun z hz k hk hs hn => Prod.ext (hz.1 k hk hs hn a hac) (hz.1 k hk hs hn c hc))
    (fun z hz => ⟨(hz.2 a hac).1,(hz.2 c hc).1⟩)
    (fun z hz => ⟨(hz.2 a hac).2,(hz.2 c hc).2⟩)

/-- Core epoch estimate with a large transverse starting coordinate. No
positive variance is required in the selected transverse coordinate. -/
theorem coreEpochTube_transverse (policy : CausalPolicy R Y A) (P : Kernel A Y)
    [IsMarkovKernel P] (support core : Finset A)
    (a c : A) (ha : a ∈ support) (hac : a ∈ core) (hc : c ∈ core)
    (inc : A → A → Y → ℝ) (x : A → ℝ) (τ : (R × (A × ℕ → Y)) → ℕ)
    (hMeas : ∀ a c, Measurable (inc a c))
    (hMean₁ : (∫ y, inc a a y+1 ∂P a) = 0) (hMean₂ : (∫ y, inc a c y ∂P a) = 0)
    (hLp₁ : MemLp (fun y => inc a a y+1) 2 (P a)) (hLp₂ : MemLp (inc a c) 2 (P a))
    (m d b : ℝ) (hm : 1 ≤ m) (hh : d+b ≤ m/4) (hs : |x a| < m/2) (ht : m ≤ |x c|) :
    (policy.tapeLaw P).real (policy.coreEpochTube support core a inc x τ d b) ≤
      64*(variance (fun y => inc a a y+1) (P a) + variance (inc a c) (P a))/m := by
  let g (y : Y) := (inc a a y+1,inc a c y)
  have hg : Measurable g := ((hMeas a a).add measurable_const).prodMk (hMeas a c)
  exact policy.tape_virtual_epoch_side P a g hg _ _ (variance_nonneg _ _) (variance_nonneg _ _)
    hMean₁ hMean₂ hLp₁ hLp₂ rfl rfl m (d+b) (x a) (x c) hm hh (Or.inr ⟨hs,ht⟩) _
    (policy.coreEpochTube_subset_pair support core a c ha hac hc inc x τ d b)

omit [MeasurableSpace R] in
/-- For the designated positive-variance transverse coordinate, the
square-root floor applies to the projection of the full tube. -/
theorem coreEpochTube_square_root
    (hBE : ShevtsovaBerryEsseen.{u}) (P : Kernel A Y) [IsMarkovKernel P]
    (support core : Finset A) (a c : A) (ha : a ∈ support) (hac : a ∈ core) (hc : c ∈ core)
    (inc : A → A → Y → ℝ)
    (hMeas : ∀ a c, Measurable (inc a c))
    (hMean₁ : (∫ y, inc a a y+1 ∂P a) = 0) (hMean₂ : (∫ y, inc a c y ∂P a) = 0)
    (hLp₁ : MemLp (fun y => inc a a y+1) 2 (P a))
    (hThird : Integrable (fun y => |inc a c y|^3) (P a))
    (hPos : 0 < variance (inc a c) (P a)) :
    ∃ m₀ C₁ C₂ : ℝ, 16 ≤ m₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {R : Type u} [MeasurableSpace R] (policy : CausalPolicy R Y A)
        (x : A → ℝ) (τ : (R × (A × ℕ → Y)) → ℕ) (m d b : ℝ),
      m₀ ≤ m → m ≤ max |x a| |x c| → 1 ≤ d+b → d+b ≤ Real.sqrt m →
      (policy.tapeLaw P).real (policy.coreEpochTube support core a inc x τ d b) ≤
        C₁*(d+b)/Real.sqrt m+C₂*m^(-(1/16):ℝ) := by
  classical
  let g (y : Y) := (inc a a y+1,inc a c y)
  let pair (w : A) (y : Y) := (inc w a y, inc w c y)
  have hg : Measurable g := ((hMeas a a).add measurable_const).prodMk (hMeas a c)
  let v₁ := variance (fun y => inc a a y+1) (P a)
  let v₂ := variance (inc a c) (P a)
  let ρ := ∫ y, |inc a c y|^3 ∂P a
  have hρ : 0 ≤ ρ := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  obtain ⟨m₀,C₁,C₂,hm₀,hC₁,hC₂,hFloor⟩ :=
    tape_virtual_epoch_floor_uniform hBE P a (support : Set A) ha g hg
      (Real.sqrt v₁) (Real.sqrt v₂) ρ (Real.sqrt_nonneg _) (Real.sqrt_pos_of_pos hPos) hρ
      hMean₁ hMean₂ hLp₁ (Real.sq_sqrt (variance_nonneg _ _)).symm (Real.sq_sqrt hPos.le).symm hThird rfl
  have hPair : ∀ y, pair a y = ((g y).1-1,(g y).2) := by intro y; simp [pair,g]
  refine ⟨m₀,C₁,C₂,hm₀,hC₁,hC₂,?_⟩
  intro R _ policy x τ m d b hm hx h₁ h₂
  exact hFloor policy pair hPair τ _ m (x a) (x c) d b hm hx h₁ h₂
    (fun z hz k hk hs hn => Prod.ext (hz.1 k hk hs hn a hac) (hz.1 k hk hs hn c hc))
    (fun z hz => ⟨(hz.2 a hac).1,(hz.2 c hc).1⟩)
    (fun z hz => ⟨(hz.2 a hac).2,(hz.2 c hc).2⟩)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
