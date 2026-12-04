module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.Attainment

@[expose] public section

open Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {H I A : Type*} {a : A}

/-- A tree routes only the hypotheses in the current class, but its
requirements still range over every ambient rival. In the manuscript
`I` is the subtype of hypotheses in the class and `hyp` its inclusion. -/
structure RequiredTree (hyp : I → H) (D : A → H → H → ℝ) (a : A) (g : I → H → ℝ) where
  topology : TreeTopology I A a
  dwell : ℕ → ℝ
  nonnegative : ∀ u, 0 ≤ dwell u
  observable : ∀ i j, ObservableBranch (fun u => 0 < D (topology.action u) (hyp i) (hyp j))
    (topology.path i) (topology.path j)
  feasible : ∀ i j, hyp i ≠ j →
    g i j ≤ ((topology.path i).map fun u => dwell u * D (topology.action u) (hyp i) j).sum

variable {hyp : I → H} {D : A → H → H → ℝ} {g g' : I → H → ℝ}

/-- Restrict the paths of a full tree. The entire ambient rival space stays in scope. -/
def AdaptiveTree.restrictRequirements (t : AdaptiveTree D a)
    (hg : ∀ i j, g i j ≤ 1) : RequiredTree hyp D a g where
  topology := {
    action := t.topology.action
    path := t.topology.path ∘ hyp
    root := fun i => t.topology.root (hyp i)
    initial := t.topology.initial
    simple := fun i => t.topology.simple (hyp i)
    ancestry := fun i j => t.topology.ancestry (hyp i) (hyp j)
    leaf := fun i j => t.topology.leaf (hyp i) (hyp j) }
  dwell := t.dwell
  nonnegative := t.nonnegative
  observable := fun i j => t.observable (hyp i) (hyp j)
  feasible := fun i j h => (hg i j).trans (t.feasible (hyp i) j h)

/-- The macroscopic path cost for a prescribed set of remaining requirements. -/
def RequiredTree.cost (t : RequiredTree hyp D a g)
    (s : A → ℝ) (c : A → A → ℝ) (κ : ℝ) (i : I) : ℝ :=
  ((t.topology.path i).map fun u => s (t.topology.action u) * t.dwell u).sum +
    κ * directedSwitchCost c a ((t.topology.path i).map t.topology.action)

private theorem directedSwitchCost_nonneg (c : A → A → ℝ) (hc : ∀ a b, 0 ≤ c a b)
    (actions : List A) (a : A) : 0 ≤ directedSwitchCost c a actions := by
  induction actions generalizing a with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact add_nonneg (hc a b) (ih b)

theorem RequiredTree.cost_nonneg (t : RequiredTree hyp D a g)
    {s : A → ℝ} {c : A → A → ℝ} {κ : ℝ} (hs : ∀ b, 0 ≤ s b)
    (hc : ∀ b b', 0 ≤ c b b') (hκ : 0 ≤ κ) (i : I) : 0 ≤ t.cost s c κ i := by
  apply add_nonneg _ (mul_nonneg hκ (directedSwitchCost_nonneg c hc _ _))
  apply List.sum_nonneg
  intro x hx
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (hs _) (t.nonnegative u)

variable [Fintype I] (prior : H → ℝ) (s : A → ℝ) (c : A → A → ℝ) (κ : ℝ)

/-- Uncapped deterministic value function `F(C,a,g)` in the converse. -/
def requiredTreeValue (hyp : I → H) (D : A → H → H → ℝ) (a : A) (g : I → H → ℝ) : ℝ :=
  sInf (range fun t : RequiredTree hyp D a g => ∑ i, prior (hyp i) * t.cost s c κ i)

/-- Deterministic value function with the paper's cap applied separately to each path. -/
def cappedRequiredTreeValue (hyp : I → H) (D : A → H → H → ℝ) (a : A)
    (g : I → H → ℝ) (cap : ℝ) : ℝ :=
  sInf (range fun t : RequiredTree hyp D a g => ∑ i, prior (hyp i) * min (t.cost s c κ i) cap)

variable (hp : ∀ h, 0 ≤ prior h) (hs : ∀ b, 0 ≤ s b)
  (hc : ∀ b b', 0 ≤ c b b') (hκ : 0 ≤ κ)

include hp hs hc hκ

private theorem requiredTreeObjectives_bddBelow :
    BddBelow (range fun t : RequiredTree hyp D a g => ∑ i, prior (hyp i) * t.cost s c κ i) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (t.cost_nonneg hs hc hκ i)

private theorem cappedRequiredTreeObjectives_bddBelow {cap : ℝ} (hcap : 0 ≤ cap) :
    BddBelow (range fun t : RequiredTree hyp D a g => ∑ i,
      prior (hyp i) * min (t.cost s c κ i) cap) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (le_min (t.cost_nonneg hs hc hκ i) hcap)

/-- Stopping inequality (B1), witnessed by a tree consisting of its root. -/
theorem requiredTreeValue_le_stop {τ : ℝ} (hτ : 0 ≤ τ) (haa : c a a = 0)
    (hreq : ∀ i j, hyp i ≠ j → g i j ≤ τ*D a (hyp i) j) :
    requiredTreeValue prior s c κ hyp D a g ≤ (∑ i : I, prior (hyp i))*s a*τ := by
  let t : RequiredTree hyp D a g := {
    topology := {
      action := fun _ => a
      path := fun _ => [0]
      root := by simp
      initial := rfl
      simple := by simp
      ancestry := by intros; rfl
      leaf := by intros; rfl }
    dwell := fun _ => τ
    nonnegative := fun _ => hτ
    observable := by intros; simp [ObservableBranch]
    feasible := by simpa using hreq }
  calc
    _ ≤ ∑ i : I, prior (hyp i) * t.cost s c κ i :=
      csInf_le (requiredTreeObjectives_bddBelow prior s c κ hp hs hc hκ) (mem_range_self t)
    _ = _ := by
      simp only [t, RequiredTree.cost, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, directedSwitchCost, haa, mul_zero]
      rw [← Finset.sum_mul]
      ring

/-- Monotonicity in all ambient requirements, the first half of (B3). -/
theorem requiredTreeValue_mono (hle : ∀ i j, g i j ≤ g' i j)
    (hne : Nonempty (RequiredTree hyp D a g')) :
    requiredTreeValue prior s c κ hyp D a g ≤ requiredTreeValue prior s c κ hyp D a g' := by
  obtain ⟨w⟩ := hne
  apply le_csInf ⟨_, mem_range_self w⟩
  rintro _ ⟨t, rfl⟩
  let t' : RequiredTree hyp D a g := {
    topology := t.topology
    dwell := t.dwell
    nonnegative := t.nonnegative
    observable := t.observable
    feasible := fun i j h => (hle i j).trans (t.feasible i j h) }
  exact csInf_le (requiredTreeObjectives_bddBelow prior s c κ hp hs hc hκ) (mem_range_self t')

/-- Scaling down every remaining requirement can reduce the optimum
by at most the same factor, the second half of (B3). -/
theorem requiredTreeValue_scale {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hne : Nonempty (RequiredTree hyp D a (fun i j => γ*g i j))) :
    γ*requiredTreeValue prior s c κ hyp D a g ≤
      requiredTreeValue prior s c κ hyp D a (fun i j => γ*g i j) := by
  obtain ⟨w⟩ := hne
  apply le_csInf ⟨_, mem_range_self w⟩
  rintro _ ⟨t, rfl⟩
  let t' : RequiredTree hyp D a g := {
    topology := t.topology
    dwell := fun u => t.dwell u / γ
    nonnegative := fun u => div_nonneg (t.nonnegative u) hγ.le
    observable := t.observable
    feasible := fun i j hij => by
      convert div_le_div_of_nonneg_right (t.feasible i j hij) hγ.le using 1
      · rw [mul_comm γ, mul_div_cancel_right₀ _ hγ.ne']
      · simp_rw [div_eq_mul_inv, mul_right_comm _ γ⁻¹]
        rw [List.sum_map_mul_right] }
  have hval := csInf_le (requiredTreeObjectives_bddBelow prior s c κ hp hs hc hκ)
    (mem_range_self t')
  apply (mul_le_mul_of_nonneg_left hval hγ.le).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm γ (prior _)]
  refine mul_le_mul_of_nonneg_left ?_ (hp _)
  dsimp [t', RequiredTree.cost]
  simp_rw [← mul_div_assoc, div_eq_mul_inv]
  rw [List.sum_map_mul_right, mul_add, mul_left_comm γ, mul_inv_cancel₀ hγ.ne', mul_one]
  exact add_le_add_right (mul_le_of_le_one_left
    (mul_nonneg hκ (directedSwitchCost_nonneg c hc _ _)) hγ₁) _

omit hp in
/-- With no switches remaining, every feasible tree costs zero after pathwise capping. -/
theorem cappedRequiredTreeValue_zero (hne : Nonempty (RequiredTree hyp D a g)) :
    cappedRequiredTreeValue prior s c κ hyp D a g 0 = 0 := by
  obtain ⟨w⟩ := hne
  have h : (range fun t : RequiredTree hyp D a g =>
      ∑ i, prior (hyp i) * min (t.cost s c κ i) 0) = {0} := by
    have hall (t : RequiredTree hyp D a g) :
        (∑ i, prior (hyp i) * min (t.cost s c κ i) 0) = 0 := by
      exact Finset.sum_eq_zero fun i _ => by rw [min_eq_right (t.cost_nonneg hs hc hκ i), mul_zero]
    ext x
    simp only [mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      exact hall t
    · rintro rfl
      exact ⟨w,hall w⟩
  rw [cappedRequiredTreeValue, h, csInf_singleton]

/-- For a normalized prior, no capped deterministic value exceeds its
per-hypothesis cap. -/
theorem cappedRequiredTreeValue_bounds {cap : ℝ} (hcap : 0 ≤ cap)
    (hprior : (∑ i : I, prior (hyp i)) ≤ 1) (hne : Nonempty (RequiredTree hyp D a g)) :
    0 ≤ cappedRequiredTreeValue prior s c κ hyp D a g cap ∧
      cappedRequiredTreeValue prior s c κ hyp D a g cap ≤ cap := by
  obtain ⟨w⟩ := hne
  constructor
  · apply le_csInf ⟨_,mem_range_self w⟩
    rintro _ ⟨t,rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (le_min (t.cost_nonneg hs hc hκ i) hcap)
  · calc
      _ ≤ ∑ i : I, prior (hyp i) * min (w.cost s c κ i) cap :=
        csInf_le (cappedRequiredTreeObjectives_bddBelow prior s c κ hp hs hc hκ hcap) (mem_range_self w)
      _ ≤ ∑ i : I, prior (hyp i) * cap := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (min_le_right _ _) (hp _)
      _ ≤ cap := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hcap hprior

/-- The per-path capped value is at most the uncapped value. -/
theorem cappedRequiredTreeValue_le_value {cap : ℝ} (hcap : 0 ≤ cap)
    (hne : Nonempty (RequiredTree hyp D a g)) :
    cappedRequiredTreeValue prior s c κ hyp D a g cap ≤
      requiredTreeValue prior s c κ hyp D a g := by
  obtain ⟨w⟩ := hne
  apply le_csInf ⟨_, mem_range_self w⟩
  rintro _ ⟨t, rfl⟩
  apply (csInf_le (cappedRequiredTreeObjectives_bddBelow prior s c κ hp hs hc hκ hcap)
    (mem_range_self t)).trans
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hp _)

/-- The cutoff is inactive when the cost of one capped path alone
exceeds the attainable uncapped value. -/
theorem cappedRequiredTreeValue_eq_value {cap pmin : ℝ} (hcap : 0 ≤ cap)
    (hmin : ∀ i : I, pmin ≤ prior (hyp i))
    (hlarge : requiredTreeValue prior s c κ hyp D a g ≤ pmin*cap)
    (hne : Nonempty (RequiredTree hyp D a g)) :
    cappedRequiredTreeValue prior s c κ hyp D a g cap =
      requiredTreeValue prior s c κ hyp D a g := by
  classical
  apply le_antisymm (cappedRequiredTreeValue_le_value prior s c κ hp hs hc hκ hcap hne)
  obtain ⟨w⟩ := hne
  apply le_csInf ⟨_, mem_range_self w⟩
  rintro _ ⟨t, rfl⟩
  by_cases hx : ∀ i, t.cost s c κ i ≤ cap
  · simp only [fun i => min_eq_left (hx i)]
    exact csInf_le (requiredTreeObjectives_bddBelow prior s c κ hp hs hc hκ) (mem_range_self t)
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    calc
      _ ≤ pmin*cap := hlarge
      _ ≤ prior (hyp i)*cap := mul_le_mul_of_nonneg_right (hmin i) hcap
      _ = prior (hyp i)*min (t.cost s c κ i) cap := by rw [min_eq_right hi.le]
      _ ≤ _ := Finset.single_le_sum
        (fun j _ => mul_nonneg (hp _) (le_min (t.cost_nonneg hs hc hκ j) hcap))
        (Finset.mem_univ i)

omit hp hs hc hκ in
/-- With the entire ambient class and unit KL budgets, the new value
is exactly the original tree objective in Theorem 1. -/
theorem requiredTreeValue_full [Fintype H] :
    requiredTreeValue prior s c κ (id : H → H) D a (fun _ _ => 1) =
      sInf (range fun t : AdaptiveTree D a => t.bayesCost prior s c κ) := by
  unfold requiredTreeValue
  congr 1
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    let tt : AdaptiveTree D a := ⟨t.topology,t.dwell,t.nonnegative,t.observable,t.feasible⟩
    exact mem_range_self tt
  · rintro ⟨t,rfl⟩
    exact mem_range_self (t.restrictRequirements (hyp := id) (g := fun _ _ => 1) fun _ _ => le_rfl)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
