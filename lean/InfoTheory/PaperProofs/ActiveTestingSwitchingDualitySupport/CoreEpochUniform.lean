module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.EpochTubeTrajectory

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {A Y : Type u} [MeasurableSpace A] [MeasurableSpace Y]
    [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]

/-- Core epoch floor, uniform over policies, seed spaces and entry points.
The low-dimensional projection chooses either the noisy out-neighbor or
the already large transverse coordinate. -/
theorem coreEpochTube_uniform (hBE : ShevtsovaBerryEsseen.{u})
    (P : Kernel A Y) [IsMarkovKernel P] (support core : Finset A) (hCore : core ⊆ support)
    (inc : A → A → Y → ℝ) (hMeas : ∀ a c, Measurable (inc a c))
    (hMean : ∀ a ∈ core, ∀ c ∈ core, (∫ y, inc a c y ∂P a) = -(if c=a then 1 else 0))
    (hLp : ∀ a ∈ core, ∀ c ∈ core, MemLp (inc a c) 2 (P a))
    (hThird : ∀ a ∈ core, ∀ c ∈ core, Integrable (fun y => |inc a c y|^3) (P a))
    (hNoise : ∀ a ∈ core, ∃ c ∈ core, c ≠ a ∧ 0 < variance (inc a c) (P a)) :
    ∃ m₀ C₁ C₂ C₃ : ℝ, 32 ≤ m₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 ≤ C₃ ∧
      ∀ {R : Type u} [MeasurableSpace R] (policy : CausalPolicy R Y A) (a : A), a ∈ core →
      ∀ (x : A → ℝ) (τ : (R × (A × ℕ → Y)) → ℕ) (m d b : ℝ),
        m₀ ≤ m → (∃ c ∈ core, m ≤ |x c|) →
        1 ≤ d+b → d+b ≤ Real.sqrt (m/2) → d+b ≤ m/4 →
        (policy.tapeLaw P).real (policy.coreEpochTube support core a inc x τ d b) ≤
          C₁*(d+b)/Real.sqrt (m/2)+C₂*(m/2)^(-(1/16):ℝ)+C₃/m := by
  classical
  let v₁ (a : A) := variance (fun y => inc a a y+1) (P a)
  let v (a c : A) := variance (inc a c) (P a)
  have hCent (a : core) : (∫ y, inc a.val a.val y+1 ∂P a.val) = 0 := by
    rw [integral_add ((hLp a.val a.property a.val a.property).integrable (by norm_num))
        (integrable_const _),hMean a.val a.property a.val a.property]
    simp
  have hLpCent (a : core) : MemLp (fun y => inc a.val a.val y+1) 2 (P a.val) :=
    (hLp a.val a.property a.val a.property).add (memLp_const _)
  choose neighbor hNbr hDist hPos using fun a : core => hNoise a.val a.property
  have hNeighbor (a : core) : (∫ y, inc a.val (neighbor a) y ∂P a.val) = 0 := by
    rw [hMean a.val a.property (neighbor a) (hNbr a)]
    simp [hDist a]
  have hPair (a : core) :
      ∃ m₀ C₁ C₂ : ℝ, 16 ≤ m₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
        ∀ {R : Type u} [MeasurableSpace R] (p : CausalPolicy R Y A) (x : A → ℝ)
          (τ : (R × (A × ℕ → Y)) → ℕ) (m d b : ℝ),
          m₀ ≤ m → m ≤ max |x a.val| |x (neighbor a)| →
          1 ≤ d+b → d+b ≤ Real.sqrt m →
          (p.tapeLaw P).real (p.coreEpochTube support core a.val inc x τ d b) ≤
            C₁*(d+b)/Real.sqrt m+C₂*m^(-(1/16):ℝ) :=
    coreEpochTube_square_root hBE P support core a.val (neighbor a)
      (hCore a.property) a.property (hNbr a) inc hMeas (hCent a) (hNeighbor a) (hLpCent a)
      (hThird a.val a.property (neighbor a) (hNbr a)) (hPos a)
  choose mCut C₁ C₂ hmCut hC₁ hC₂ hFloor using hPair
  let cutoff := 2*(16+∑ a, mCut a)
  let B₁ := 1+∑ a : core, C₁ a
  let B₂ := 1+∑ a : core, C₂ a
  let B₃ := ∑ a : core, ∑ c : core, 64*(v₁ a.val+v a.val c.val)
  have hK0 : 32 ≤ cutoff := by
    change 32 ≤ 2*(16+∑ a : core, mCut a)
    have hh : 0 ≤ ∑ a : core, mCut a := Finset.sum_nonneg fun a _ => (by linarith [hmCut a])
    linarith
  have hB₁ : 0 < B₁ := by
    have hh : 0 ≤ ∑ a : core, C₁ a := Finset.sum_nonneg fun a _ => (hC₁ a).le
    change 0 < 1+∑ a : core, C₁ a
    linarith only [hh]
  have hB₂ : 0 < B₂ := by
    have hh : 0 ≤ ∑ a : core, C₂ a := Finset.sum_nonneg fun a _ => (hC₂ a).le
    change 0 < 1+∑ a : core, C₂ a
    linarith only [hh]
  have hV (a c : core) : 0 ≤ 64*(v₁ a.val+v a.val c.val) :=
    mul_nonneg (by norm_num) (add_nonneg (variance_nonneg _ _) (variance_nonneg _ _))
  have hB₃ : 0 ≤ B₃ := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => hV a c
  refine ⟨cutoff,B₁,B₂,B₃,hK0,hB₁,hB₂,hB₃,?_⟩
  intro R _ policy a ha x τ m d b hm hx hh hSqrt hQuart
  let aa : core := ⟨a,ha⟩
  have hBelow : mCut aa ≤ m/2 := by
    have hh := Finset.single_le_sum (s := Finset.univ) (f := mCut)
      (fun a _ => (by linarith [hmCut a])) (Finset.mem_univ aa)
    change 2*(16+∑ a : core, mCut a) ≤ m at hm
    linarith only [hm,hh]
  have h₁ : C₁ aa ≤ B₁ := by
    have hh := Finset.single_le_sum (s := Finset.univ) (f := C₁)
      (fun a _ => (hC₁ a).le) (Finset.mem_univ aa)
    change C₁ aa ≤ 1+∑ a : core, C₁ a
    linarith only [hh]
  have h₂ : C₂ aa ≤ B₂ := by
    have hh := Finset.single_le_sum (s := Finset.univ) (f := C₂)
      (fun a _ => (hC₂ a).le) (Finset.mem_univ aa)
    change C₂ aa ≤ 1+∑ a : core, C₂ a
    linarith only [hh]
  have hm1 : 1 ≤ m := by linarith
  by_cases hPair : m/2 ≤ max |x a| |x (neighbor aa)|
  · have hb := hFloor aa policy x τ (m/2) d b hBelow hPair hh hSqrt
    refine hb.trans ?_
    apply (add_le_add ?_ ?_).trans (le_add_of_nonneg_right (div_nonneg hB₃ (by linarith)))
    · apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_right h₁ (by linarith)
    · exact mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg (by linarith) _)
  · obtain ⟨c,hc,hxc⟩ := hx
    have hAbs : |x a| < m/2 := (le_max_left ..).trans_lt (lt_of_not_ge hPair)
    have hNe : c ≠ a := by intro he; rw [he] at hxc; linarith
    have hMeanC : (∫ y, inc a c y ∂P a) = 0 := by rw [hMean _ ha _ hc]; simp [hNe]
    have hcB := policy.coreEpochTube_transverse P support core a c (hCore ha) ha hc inc x τ
      hMeas (hCent aa) hMeanC (hLpCent aa) (hLp a ha c hc) m d b hm1 hQuart hAbs hxc
    let cc : core := ⟨c,hc⟩
    have hSum : 64*(v₁ a+v a c) ≤ B₃ := by
      refine (Finset.single_le_sum (s := Finset.univ) (f := fun c : core => 64*(v₁ a+v a c.val))
        (fun c _ => hV aa c) (Finset.mem_univ cc)).trans ?_
      exact Finset.single_le_sum (s := Finset.univ)
        (fun a _ => Finset.sum_nonneg fun c _ => hV a c) (Finset.mem_univ aa)
    refine (hcB.trans (div_le_div_of_nonneg_right hSum (by linarith))).trans ?_
    apply le_add_of_nonneg_left
    positivity

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
