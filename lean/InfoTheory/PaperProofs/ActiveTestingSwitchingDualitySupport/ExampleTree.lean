module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.Separation
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.Tree
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- The switch destinations on a route, with repeated adjacent actions removed. -/
def switchDestinations {A : Type*} [DecidableEq A] (current : A) : List A → List A
  | [] => []
  | a :: actions =>
    if a = current then switchDestinations a actions else a :: switchDestinations a actions

private theorem no_unvisited_switch {A : Type*} [DecidableEq A] (a current : A)
    (l : List A) (hne : a ≠ current) (hm : a ∉ switchDestinations current l) :
    a ∉ l := by
  induction l generalizing current with
  | nil => simp
  | cons b l ih =>
    by_cases hb : b = current
    · subst b
      have htail : a ∉ l := ih current hne (by simpa [switchDestinations] using hm)
      simpa [hne] using htail
    · simp [switchDestinations, hb] at hm
      simpa [hm.1] using ih b hm.1 hm.2

private theorem first_switch_ne_current {A : Type*} [DecidableEq A] (a : A) (l : List A) :
    (switchDestinations a l).head? ≠ some a := by
  induction l with
  | nil => simp [switchDestinations]
  | cons b l ih =>
    by_cases hb : b = a
    · simpa [switchDestinations, hb] using ih
    · simp [switchDestinations, hb]

private theorem same_first_switch {A : Type*} [DecidableEq A] (a : A) (action : ℕ → A)
    (test : ℕ → Prop) (hn : ∀ u, action u = a → ¬ test u)
    {p q : List ℕ} (h : ObservableBranch test p q) :
    (switchDestinations a (p.map action)).head? = (switchDestinations a (q.map action)).head? := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [ObservableBranch]
  | cons u p ih =>
    cases q with
    | nil => simp [ObservableBranch] at h
    | cons v q =>
      obtain ⟨rfl, hu⟩ := h
      by_cases ha : action u = a
      · simp only [List.map_cons, switchDestinations, ha, ite_true]
        exact ih (hu.resolve_left (hn u ha))
      · simp [switchDestinations, ha]

private theorem aggregate_dose {A : Type*} [Fintype A] [DecidableEq A] (p : List ℕ) (a : ℕ → A)
    (x : ℕ → ℝ) (k : A → ℝ) :
    ∑ b, (((p.map fun u => if a u = b then x u else 0).sum) * k b) =
      (p.map fun u => x u * k (a u)).sum := by
  induction p with
  | nil => simp
  | cons u p ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    simp [ite_mul, eq_comm]

private theorem aggregate_nonnegative {A : Type*} [DecidableEq A] (a : ℕ → A)
    (x : ℕ → ℝ) (hx : ∀ u, 0 ≤ x u) (p : List ℕ) (b : A) :
    0 ≤ (p.map fun u => if a u = b then x u else 0).sum := by
  induction p with
  | nil => simp
  | cons u p ih =>
    simpa only [List.map_cons, List.sum_cons] using
      add_nonneg (by split <;> first | exact hx u | exact le_rfl) ih

private theorem count_cost {A : Type*} [DecidableEq A] (a : A) (l : List A) :
    directedSwitchCost (fun b c => if b = c then 0 else 1) a l =
      (switchDestinations a l).length := by
  induction l generalizing a with
  | nil => simp [directedSwitchCost, switchDestinations]
  | cons b l ih =>
    by_cases hab : a = b
    · subst b
      simp [directedSwitchCost, switchDestinations, ih]
    · simp [directedSwitchCost, switchDestinations, hab, Ne.symm hab, ih, add_comm]

def separationTreeRoute {d : ℝ} (t : AdaptiveTree (separationKL d) 0) (i : Fin 3) : Route :=
  ⟨fun b => ((t.topology.path i).map fun u =>
      if t.topology.action u = b then t.dwell u else 0).sum,
    switchDestinations 0 ((t.topology.path i).map t.topology.action)⟩

/-- The path sums and directed switching cost of the tree are preserved exactly by aggregation. -/
theorem separationTreeRoute_cost {d : ℝ} (t : AdaptiveTree (separationKL d) 0) (i : Fin 3) :
    (separationTreeRoute t i).cost =
      t.cost (fun _ => 1) (fun a b => if a = b then 0 else 1) (1 / 4) i := by
  unfold separationTreeRoute Route.cost AdaptiveTree.cost
  rw [count_cost]
  dsimp only
  have he := aggregate_dose (t.topology.path i) t.topology.action t.dwell (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  simp [div_eq_mul_inv, mul_comm]

/-- Feasible trees give compatible routes, including the common first switch of
hypotheses 1 and 2. This uses their exact equality of KL rows at the initial action. -/
theorem separationTreeRoute_compatible {d : ℝ} (t : AdaptiveTree (separationKL d) 0) :
    CompatibleRoutes d (separationTreeRoute t) := by
  refine ⟨fun i => ⟨⟨fun a => aggregate_nonnegative _ _ t.nonnegative _ _, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro a ha h
    have hnot := no_unvisited_switch a 0 _ ha h
    change ((t.topology.path i).map fun u =>
      if t.topology.action u = a then t.dwell u else 0).sum = 0
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    have hne : t.topology.action u ≠ a := fun he =>
      hnot (he ▸ List.mem_map_of_mem hu)
    simp [hne]
  · intro j hj
    change 1 ≤ ∑ a, (((t.topology.path i).map fun u =>
      if t.topology.action u = a then t.dwell u else 0).sum) * separationKL d a i j
    rw [aggregate_dose (t.topology.path i) t.topology.action t.dwell
      (fun a => separationKL d a i j)]
    exact t.feasible i j hj.symm
  · apply same_first_switch 0 t.topology.action
      (fun u => 0 < separationKL d (t.topology.action u) 1 2) _ (t.observable 1 2)
    intro u hu
    norm_num [hu, separationKL]
  · intro i
    exact first_switch_ne_current 0 _

def separationPathCost {K : Fin 3 → Fin 3 → Fin 3 → ℝ} (t : AdaptiveTree K 0) : Fin 3 → ℝ :=
  t.cost (fun _ => 1) (fun a b => if a = b then 0 else 1) (1 / 4)

def largestCost (v : Fin 3 → ℝ) : ℝ := max (v 0) (max (v 1) (v 2))

private theorem largest_upper_iff (v : Fin 3 → ℝ) (z : ℝ) :
    largestCost v ≤ z ↔ MinimaxBound v z := by
  simp only [largestCost, max_le_iff, MinimaxBound]
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2⟩

/-- Lower bounds for every feasible adaptive switching tree in the example. -/
theorem separation_actual_tree_lower {d : ℝ} (hd : d < 2) (t : AdaptiveTree (separationKL d) 0) :
    29 / 60 ≤ bayesianCost (separationPathCost t) ∧
      3 / 5 ≤ largestCost (separationPathCost t) ∧ 1 / 2 ≤ separationPathCost t 0 := by
  have hp := separationTreeRoute_compatible t
  have hb := separation_tree_lower d hd _ hp
  have hcost := separationTreeRoute_cost t
  change ∀ i, (separationTreeRoute t i).cost = separationPathCost t i at hcost
  have he := funext hcost
  rw [he] at hb
  refine ⟨hb.1, hb.2 _ ((largest_upper_iff _ _).mp le_rfl), ?_⟩
  simpa [hcost] using separation_oracle_lower d hd 0 _ (hp.1 0)

def separationWitnessPath : Fin 3 → List ℕ := ![[0, 1], [0, 2, 3], [0, 2, 4]]

def separationWitnessAction (flip : Bool) (u : ℕ) : Fin 3 :=
  if u = 2 then (if flip then 2 else 1) else if u = 3 then 1 else if u = 4 then 2 else 0

def separationWitnessDwell (u : ℕ) : ℝ :=
  if u = 1 then 1 / 2 else if u = 3 ∨ u = 4 then 1 / 10 else 0

def separationWitnessTopology (flip : Bool) : TreeTopology (Fin 3) (Fin 3) 0 where
  action := separationWitnessAction flip
  path := separationWitnessPath
  root := by decide
  initial := rfl
  simple := by decide
  ancestry := by
    intro i j u hi hj
    fin_cases i <;> fin_cases j <;>
      simp [separationWitnessPath] at hi hj ⊢ <;> rcases hi with rfl | rfl | rfl <;>
      simp_all
  leaf := by decide

/-- The two explicit trees, probing at action 1 or 2 and using the favorable action
for the final positive dwell on each branch. -/
def separationWitness (d : ℝ) (hd : 0 < d) (flip : Bool) :
    AdaptiveTree (separationKL d) 0 where
  topology := separationWitnessTopology flip
  dwell := separationWitnessDwell
  nonnegative := by
    intro u
    unfold separationWitnessDwell
    split
    · norm_num
    · split <;> norm_num
  observable := by
    intro i j
    cases flip <;> fin_cases i <;> fin_cases j <;>
      norm_num [separationWitnessTopology, separationWitnessPath, separationWitnessAction, ObservableBranch, separationKL] <;>
      linarith
  feasible := by
    intro i j hij
    cases flip <;> fin_cases i <;> fin_cases j <;>
      first | contradiction |
      norm_num [separationWitnessTopology, separationWitnessPath, separationWitnessAction,
        separationWitnessDwell, separationKL]

/-- Exact cost vectors of the two witness trees. -/
theorem separation_witness_costs (d : ℝ) (hd : 0 < d) :
    separationPathCost (separationWitness d hd false) = ![1 / 2, 7 / 20, 3 / 5] ∧
      separationPathCost (separationWitness d hd true) = ![1 / 2, 3 / 5, 7 / 20] := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [separationPathCost, separationWitness, AdaptiveTree.cost, separationWitnessTopology,
      separationWitnessPath, separationWitnessAction, separationWitnessDwell, directedSwitchCost]

/-- The Bayesian and deterministic minimax optima are attained with their printed exact values. -/
theorem separation_tree_optima {d : ℝ} (hpos : 0 < d) (hd : d < 2) :
    IsLeast (Set.range fun t : AdaptiveTree (separationKL d) 0 =>
      bayesianCost (separationPathCost t)) (29 / 60) ∧
    IsLeast (Set.range fun t : AdaptiveTree (separationKL d) 0 =>
      largestCost (separationPathCost t)) (3 / 5) := by
  have ht := (separation_witness_costs d hpos).1
  constructor
  · refine ⟨⟨separationWitness d hpos false, by dsimp only; rw [ht]; norm_num [bayesianCost, Fin.sum_univ_three]⟩, ?_⟩
    rintro z ⟨t, rfl⟩
    exact (separation_actual_tree_lower hd t).1
  · refine ⟨⟨separationWitness d hpos false, by dsimp only; rw [ht]; norm_num [largestCost]⟩, ?_⟩
    rintro z ⟨t, rfl⟩
    exact (separation_actual_tree_lower hd t).2.1

/-- Arbitrary randomized trees still pay at least one half in expectation under
hypothesis zero. Extended expectation handles mixtures with unbounded cost. -/
theorem separation_randomized_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℝ} (hd : d < 2)
    (tree : Ω → AdaptiveTree (separationKL d) 0) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤
      ∫⁻ w, ENNReal.ofReal (separationPathCost (tree w) 0) ∂μ := by
  calc
    ENNReal.ofReal (1 / 2 : ℝ) =
        ∫⁻ _, ENNReal.ofReal (1 / 2 : ℝ) ∂μ := by simp [lintegral_const]
    _ ≤ ∫⁻ w, ENNReal.ofReal (separationPathCost (tree w) 0) ∂μ :=
      lintegral_mono fun w => ENNReal.ofReal_le_ofReal (separation_actual_tree_lower hd (tree w)).2.2

/-- The fair mixture has the same Bayesian cost and the smaller worst-case cost. -/
theorem separation_fair_mixture {d : ℝ} (hd : 0 < d) :
    let v := fun i =>
      (separationPathCost (separationWitness d hd false) i +
        separationPathCost (separationWitness d hd true) i) / 2
    bayesianCost v = 29 / 60 ∧ largestCost v = 1 / 2 := by
  obtain ⟨h₁, h₂⟩ := separation_witness_costs d hd
  dsimp only
  rw [h₁, h₂]
  norm_num [bayesianCost, largestCost, Fin.sum_univ_three]


/-- The attaining oracle costs for the three hypotheses, in order. -/
def oracleCost : Fin 3 → ℝ := ![1 / 2, 7 / 20, 7 / 20]

/-- The oracle can directly take its best action, independently for each true hypothesis.
The path list records each switch from the initial action, and the dwell vector is indexed
by action. -/
def oracleRoute : Fin 3 → Route :=
  ![⟨![1 / 2, 0, 0], []⟩, ⟨![0, 1 / 10, 0], [1]⟩, ⟨![0, 0, 1 / 10], [2]⟩]

private theorem oracleRoute_feasible (d : ℝ) (i : Fin 3) : (oracleRoute i).Feasible d i := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a
    fin_cases i <;> fin_cases a <;> norm_num [oracleRoute]
  · intro a ha hs
    fin_cases i <;> fin_cases a <;> simp_all [oracleRoute]
  · intro j hj
    fin_cases i <;> fin_cases j <;>
      first | contradiction | norm_num [oracleRoute, separationKL, Fin.sum_univ_three]

private theorem oracleRoute_cost (i : Fin 3) : (oracleRoute i).cost = oracleCost i := by
  fin_cases i <;> norm_num [oracleRoute, oracleCost, Route.cost, Fin.sum_univ_three]

/-- The oracle optimizes over a separate feasible path for each true hypothesis.
Each attaining path stays at action 0 or switches directly to its best action. -/
theorem separation_oracle_optimum {d : ℝ} (hd : d < 2) :
    (∀ i, IsLeast {z : ℝ | ∃ p : Route, p.Feasible d i ∧ p.cost = z} (oracleCost i)) ∧
      bayesianCost oracleCost = 2 / 5 := by
  constructor
  · intro i
    refine ⟨⟨oracleRoute i, oracleRoute_feasible d i, oracleRoute_cost i⟩, ?_⟩
    rintro z ⟨p, hp, rfl⟩
    rw [show oracleCost i = (if i = 0 then 1 / 2 else 7 / 20) by
      fin_cases i <;> norm_num [oracleCost]]
    exact separation_oracle_lower d hd i p hp
  · norm_num [bayesianCost, oracleCost, Fin.sum_univ_three]

/-- The positive exploration gap in Proposition 1. The Bayesian value is characterized by
`separation_tree_optima`, and the oracle value by `separation_oracle_optimum`. -/
theorem separation_exploration_gap : (29 / 60 : ℝ) - 2 / 5 = (1 / 4) / 3 ∧
    (29 / 60 : ℝ) - 2 / 5 = 1 / 12 := by norm_num

/-- Exponential rate equation in Proposition 1. The interval selects the desired root and
certifies the only two bounds on its reverse divergence used by the finite tree argument. -/
theorem separation_exponential_rate :
    ∃ r ∈ Set.Icc (13 : ℝ) 14, r - 1 - Real.log r = 10 ∧
      0 < 1 / r - 1 + Real.log r ∧ 1 / r - 1 + Real.log r < 2 := by
  have hlog13 : 2 < Real.log 13 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have hlog14 : Real.log 14 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    have h₀ : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hp : (5 / 2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ h₀ (by norm_num) (by decide)
    nlinarith
  let f := fun r : ℝ => r - 1 - Real.log r
  have hcont : ContinuousOn f (Set.Icc 13 14) :=
    (continuous_id.sub continuous_const).continuousOn.sub
      (Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [hx.1]))
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by norm_num : (13 : ℝ) ≤ 14) hcont
    (show (10 : ℝ) ∈ Set.Icc (f 13) (f 14) from ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩)
  have hr0 : 0 < r := by linarith [hr.1]
  have hlower : 2 < Real.log r :=
    hlog13.trans_le (Real.strictMonoOn_log.monotoneOn (by norm_num) hr0 hr.1)
  have hupper : Real.log r < 2.8 := by
    have h14 : r ≤ (2 : ℝ) ^ 4 := hr.2.trans (by norm_num)
    have hlog := Real.strictMonoOn_log.monotoneOn hr0 (by norm_num) h14
    rw [Real.log_pow] at hlog
    norm_num at hlog
    linarith [Real.log_two_lt_d9]
  have hinv : 1 / r ≤ 1 / 13 :=
    (div_le_div_iff_of_pos_left (by norm_num) hr0 (by norm_num)).mpr hr.1
  refine ⟨r, hr, he, ?_, ?_⟩
  · linarith [show 0 ≤ 1 / r by positivity]
  · linarith

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
