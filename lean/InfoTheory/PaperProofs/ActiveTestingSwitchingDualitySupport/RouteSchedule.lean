module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroModel

@[expose] public section

open scoped BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {A U : Type*}

/-- The planned action stream for a finite list of samples. -/
def listedSchedule (fallback : A) (samples : List A) (k : ℕ) : A :=
  (samples[k]?).getD fallback

theorem listedSchedule_sum {B : Type*} [AddCommMonoid B]
    (fallback : A) (samples : List A) (f : A → B) :
    (∑ n ∈ Finset.range samples.length, f (listedSchedule fallback samples n)) =
      (samples.map f).sum := by
  induction samples with
  | nil => simp
  | cons a bs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [listedSchedule, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih,add_comm]

theorem listedSchedule_cost (fallback : A) (samples : List A) (s : A → ℝ)
    (w : A → A → ℝ) (a₀ : A) :
    actionCost s w a₀ (listedSchedule fallback samples) samples.length =
      (samples.map s).sum + directedSwitchCost w a₀ samples := by
  induction samples generalizing a₀ with
  | nil => simp [actionCost,directedSwitchCost]
  | cons a bs ih =>
    unfold actionCost
    rw [List.length_cons, Finset.sum_range_succ']
    have hh (k : ℕ) : stepCost s w a₀ (listedSchedule fallback (a::bs)) (k+1) =
        stepCost s w a (listedSchedule fallback bs) k := by
      cases k <;> simp [stepCost,listedSchedule]
    simp_rw [hh]
    change actionCost s w a (listedSchedule fallback bs) bs.length +
      stepCost s w a₀ (listedSchedule fallback (a::bs)) 0 =
      _
    rw [ih]
    simp only [stepCost,eq_self,ite_true,listedSchedule,List.getElem?_cons_zero,Option.getD_some,
      List.map_cons,List.sum_cons,directedSwitchCost]
    ring

/-- Expand each node into its consecutive observations at one action. -/
def routeSamples (action : U → A) (count : U → ℕ) (route : List U) : List A :=
  route.flatMap (fun u => List.replicate (count u) (action u))

theorem routeSamples_sum (action : U → A) (count : U → ℕ) (route : List U) (f : A → ℝ) :
    ((routeSamples action count route).map f).sum =
      (route.map fun u => (count u:ℝ)*f (action u)).sum := by
  induction route with
  | nil => simp [routeSamples]
  | cons u tail ih =>
    simp only [routeSamples, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_replicate, List.sum_replicate, nsmul_eq_mul, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

private theorem directedSwitchCost_same_block (c : A → A → ℝ) (hd : ∀ a, c a a = 0)
    (a b : A) (len : ℕ) (tail : List A) :
    directedSwitchCost c a (List.replicate (len+1) b ++ tail) =
      c a b + directedSwitchCost c b tail := by
  induction len generalizing a with
  | zero => rfl
  | succ len ih =>
    rw [List.replicate_succ,List.cons_append,directedSwitchCost,ih,hd,zero_add]

theorem routeSamples_switchCost (action : U → A) (count : U → ℕ) (route : List U)
    (c : A → A → ℝ) (hd : ∀ a, c a a = 0) (a₀ : A)
    (hpos : ∀ u ∈ route, 0 < count u) :
    directedSwitchCost c a₀ (routeSamples action count route) =
      directedSwitchCost c a₀ (route.map action) := by
  induction route generalizing a₀ with
  | nil => rfl
  | cons u tail ih =>
    have hu := hpos u (List.mem_cons_self)
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    change directedSwitchCost c a₀ (List.replicate (count u) (action u) ++
      routeSamples action count tail) = _
    rw [hn,directedSwitchCost_same_block c hd,ih (action u) (fun v hv => hpos v (List.mem_cons_of_mem _ hv))]
    rfl

variable {H : Type*}

/-- Integral sample count for one node in the achievability proof. The
positive probe budget also samples nodes of zero nominal dwell. -/
def inflatedDwellCount (L ε : ℝ) (probe : ℕ) (dwell : ℝ) : ℕ :=
  probe + ⌈(1+ε)*L*dwell⌉₊

theorem inflatedDwellCount_bounds {L ε dwell : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hτ : 0 ≤ dwell) (probe : ℕ) :
    (1+ε)*L*dwell ≤ (inflatedDwellCount L ε probe dwell : ℝ) ∧
    (inflatedDwellCount L ε probe dwell : ℝ) ≤ (1+ε)*L*dwell+probe+1 := by
  let x := (1+ε)*L*dwell
  have h₀ : 0 ≤ x := by dsimp [x]; positivity
  have h1 := Nat.le_ceil x
  have h2 := Nat.ceil_lt_add_one h₀
  have hp : 0 ≤ (probe:ℝ) := Nat.cast_nonneg _
  simp only [inflatedDwellCount, Nat.cast_add]
  change x ≤ (probe:ℝ)+(⌈x⌉₊:ℝ) ∧ (probe:ℝ)+(⌈x⌉₊:ℝ) ≤ x+(probe:ℝ)+1
  exact ⟨by linarith only [h1,hp],by linarith only [h2]⟩

/-- On the intended route the mean terminal likelihood is at least
the inflated KL requirement, directly from the paper's tree constraint. -/
theorem tree_route_mean_score_ge {D : A → H → H → ℝ} {a₀ : A}
    (t : AdaptiveTree D a₀) (hD : ∀ a i j, 0 ≤ D a i j)
    (i j : H) (hne : i ≠ j) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (probe : ℕ) :
    let counts := fun u => inflatedDwellCount L ε probe (t.dwell u)
    let samples := routeSamples t.topology.action counts (t.topology.path i)
    (1+ε)*L ≤
      ∑ n ∈ Finset.range samples.length, D (listedSchedule a₀ samples n) i j := by
  dsimp only
  rw [listedSchedule_sum a₀ _ (fun a => D a i j), routeSamples_sum]
  have hw : 0 ≤ (1+ε)*L := by positivity
  have hfeas := mul_le_mul_of_nonneg_left (t.feasible i j hne) hw
  rw [mul_one] at hfeas
  refine hfeas.trans ?_
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro u h
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (inflatedDwellCount_bounds hL hε (t.nonnegative u) probe).1 (hD (t.topology.action u) i j)

/-- On a planned route the transition charge is exact; the only
sampling overhead is rounding and the extra probes. -/
theorem tree_route_cost_le {D : A → H → H → ℝ} {a₀ : A}
    (t : AdaptiveTree D a₀) (i : H) (s : A → ℝ) (c : A → A → ℝ)
    (hs : ∀ a, 0 ≤ s a) (hc : ∀ a, c a a = 0) {κ L ε : ℝ}
    (hL : 0 < L) (hε : 0 ≤ ε) {probe : ℕ} (hp : 0 < probe) :
    let counts := fun u => inflatedDwellCount L ε probe (t.dwell u)
    let samples := routeSamples t.topology.action counts (t.topology.path i)
    actionCost s (fun a b => κ*c a b*L) a₀ (listedSchedule a₀ samples) samples.length / L ≤
      (1+ε)*(((t.topology.path i).map fun u => s (t.topology.action u)*t.dwell u).sum) +
      κ*directedSwitchCost c a₀ ((t.topology.path i).map t.topology.action) +
      (probe+1)/L * (((t.topology.path i).map fun u => s (t.topology.action u)).sum) := by
  dsimp only
  have hCounts (u : ℕ) :
      0 < inflatedDwellCount L ε probe (t.dwell u) := hp.trans_le (Nat.le_add_right _ _)
  rw [listedSchedule_cost,routeSamples_sum,routeSamples_switchCost t.topology.action
    (fun u => inflatedDwellCount L ε probe (t.dwell u)) (t.topology.path i)
    (fun a b => κ*c a b*L) (fun a => by simp [hc]) a₀ (fun u _ => hCounts u)]
  have hsw (p : List A) (a : A) :
      directedSwitchCost (fun a b => κ*c a b*L) a p = (κ*directedSwitchCost c a p)*L := by
    induction p generalizing a with
    | nil => simp [directedSwitchCost]
    | cons b bs ih =>
      rw [directedSwitchCost,directedSwitchCost,ih]
      ring
  rw [hsw,add_div,mul_div_cancel_right₀ _ hL.ne']
  have hmul :
      (((t.topology.path i).map fun u =>
        (inflatedDwellCount L ε probe (t.dwell u):ℝ)*s (t.topology.action u)).sum)/L ≤
        (1+ε)*(((t.topology.path i).map fun u => s (t.topology.action u)*t.dwell u).sum) +
        (probe+1)/L*(((t.topology.path i).map fun u => s (t.topology.action u)).sum) := by
    apply (div_le_iff₀ hL).mpr
    have hs' (u : ℕ) := mul_le_mul_of_nonneg_right
      (inflatedDwellCount_bounds hL.le hε (t.nonnegative u) probe).2 (hs (t.topology.action u))
    have he (u : ℕ) :
        ((1+ε)*L*t.dwell u+probe+1)*s (t.topology.action u) =
          ((1+ε)*L)*(s (t.topology.action u)*t.dwell u) + (probe+1)*s (t.topology.action u) := by ring
    calc
      _ ≤ ((t.topology.path i).map fun u => ((1+ε)*L)*(s (t.topology.action u)*t.dwell u) +
          ((probe:ℝ)+1)*s (t.topology.action u)).sum :=
        List.sum_le_sum fun u _ => (hs' u).trans_eq (he u)
      _ = _ := by
        rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]
        field_simp
  linarith only [hmul]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
