import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {L R : Type*}

def bipartiteGraph (E : Finset (L × R)) : SimpleGraph (L ⊕ R) where
  Adj a b := match a, b with
    | Sum.inl i, Sum.inr j | Sum.inr j, Sum.inl i => (i, j) ∈ E
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

noncomputable def leftDegree (E : Finset (L × R)) (i : L) : ℕ :=
  (E.filter fun e => e.1 = i).card

noncomputable def rightDegree (E : Finset (L × R)) (j : R) : ℕ :=
  (E.filter fun e => e.2 = j).card

private theorem bipartiteGraph_insert (E : Finset (L × R)) (i : L) (j : R) :
    bipartiteGraph (insert (i, j) E) = bipartiteGraph E ⊔ SimpleGraph.edge (.inl i) (.inr j) := by
  ext a b
  cases a <;> cases b <;>
    simp [bipartiteGraph, SimpleGraph.sup_adj, SimpleGraph.adj_edge, eq_comm, or_comm]

private theorem acyclic_insert_of_leaf (E : Finset (L × R)) (i : L) (j : R)
    (hacyc : (bipartiteGraph E).IsAcyclic) (hzero : leftDegree E i = 0 ∨ rightDegree E j = 0) :
    (bipartiteGraph (insert (i, j) E)).IsAcyclic := by
  rw [bipartiteGraph_insert]
  apply hacyc.sup_edge_of_not_reachable
  have left_isolated (h : leftDegree E i = 0) :
      ∀ a, ¬ (bipartiteGraph E).Adj (.inl i) a := by
    intro a ha
    cases a with
    | inl k => exact ha
    | inr l =>
      have hpos := Finset.card_pos.mpr
        (show (E.filter (fun e => e.1 = i)).Nonempty from ⟨(i, l), Finset.mem_filter.mpr ⟨ha, rfl⟩⟩)
      exact hpos.ne' h
  have right_isolated (h : rightDegree E j = 0) :
      ∀ a, ¬ (bipartiteGraph E).Adj (.inr j) a := by
    intro a ha
    cases a with
    | inr k => exact ha
    | inl l =>
      have hpos := Finset.card_pos.mpr
        (show (E.filter (fun e => e.2 = j)).Nonempty from ⟨(l, j), Finset.mem_filter.mpr ⟨ha, rfl⟩⟩)
      exact hpos.ne' h
  intro hr
  rcases hzero with h | h
  · obtain ⟨p⟩ := hr
    cases p with
    | cons ha p => exact left_isolated h _ ha
  · obtain ⟨p⟩ := hr.symm
    cases p with
    | cons ha p => exact right_isolated h _ ha

private theorem leftDegree_insert (E : Finset (L × R)) (i : L) (j : R) (h : (i, j) ∉ E)
    (x : L) : leftDegree (insert (i, j) E) x = leftDegree E x + if i = x then 1 else 0 := by
  have hn : (i, j) ∉ E.filter (fun e => e.1 = x) := fun he => h (Finset.mem_filter.mp he).1
  by_cases hix : i = x
  · subst x
    simp [leftDegree, Finset.filter_insert, Finset.card_insert_of_notMem hn]
  · simp [leftDegree, Finset.filter_insert, hix]

private theorem rightDegree_insert (E : Finset (L × R)) (i : L) (j : R) (h : (i, j) ∉ E)
    (x : R) : rightDegree (insert (i, j) E) x = rightDegree E x + if j = x then 1 else 0 := by
  have hn : (i, j) ∉ E.filter (fun e => e.2 = x) := fun he => h (Finset.mem_filter.mp he).1
  by_cases hjx : j = x
  · subst x
    simp [rightDegree, Finset.filter_insert, Finset.card_insert_of_notMem hn]
  · simp [rightDegree, Finset.filter_insert, hjx]

private noncomputable def supportCount {X : Type*} [Fintype X] (d : X → ℕ) : ℕ :=
  ∑ x, if 0 < d x then 1 else 0

private noncomputable def lowerAt {X : Type*} (d : X → ℕ) (x : X) : X → ℕ :=
  Function.update d x (d x - 1)

private theorem sum_lowerAt {X : Type*} [Fintype X] (d : X → ℕ) (x : X) (h : 0 < d x) :
    (∑ y, lowerAt d x y) + 1 = ∑ y, d y := by
  have hex : (∑ y ∈ Finset.univ.erase x, lowerAt d x y) =
      ∑ y ∈ Finset.univ.erase x, d y := by
    apply Finset.sum_congr rfl
    intro y hy
    simp [lowerAt, Function.update_of_ne (Finset.ne_of_mem_erase hy)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), ← Finset.sum_erase_add _ d (Finset.mem_univ x),
    hex]
  simp only [lowerAt, Function.update_self]
  omega

private theorem support_lowerAt {X : Type*} [Fintype X] (d : X → ℕ) (x : X) (h : 0 < d x) :
    supportCount (lowerAt d x) + (if d x = 1 then 1 else 0) = supportCount d := by
  unfold supportCount
  have hex : (∑ y ∈ Finset.univ.erase x, if 0 < lowerAt d x y then 1 else 0) =
      ∑ y ∈ Finset.univ.erase x, if 0 < d y then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro y hy
    simp [lowerAt, Function.update_of_ne (Finset.ne_of_mem_erase hy)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
    ← Finset.sum_erase_add _ (fun y => if 0 < d y then 1 else 0) (Finset.mem_univ x), hex]
  simp only [lowerAt, Function.update_self, ite_eq_left h]
  by_cases hx : d x = 1
  · simp [hx]
  · have : 0 < d x - 1 := by omega
    simp [hx, this]

private theorem twice_support_le_of_no_leaf {X : Type*} [Fintype X] (d : X → ℕ)
    (h : ∀ x, d x ≠ 1) : 2 * supportCount d ≤ ∑ x, d x := by
  rw [supportCount, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hx := h x
  split <;> omega

private theorem support_eq_of_small {X : Type*} [Fintype X] (d : X → ℕ)
    (h : ∀ x, d x ≤ 1) : supportCount d = ∑ x, d x := by
  unfold supportCount
  apply Finset.sum_congr rfl
  intro x _
  have hx := h x
  split <;> omega

private theorem choose_leaf_pair [Fintype L] [Fintype R] (d : L → ℕ) (e : R → ℕ)
    {K : ℕ} (hK : 0 < K) (hd : ∑ i, d i = K) (he : ∑ j, e j = K)
    (hbudget : K + 1 ≤ supportCount d + supportCount e) :
    ∃ i j, 0 < d i ∧ 0 < e j ∧ (d i = 1 ∨ e j = 1) ∧
      (K = 1 ∨ K ≤ supportCount (lowerAt d i) + supportCount (lowerAt e j)) := by
  have someL : ∃ i, 0 < d i := by
    by_contra! h
    have : (∑ i, d i) = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
    omega
  have someR : ∃ j, 0 < e j := by
    by_contra! h
    have : (∑ j, e j) = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (h j)
    omega
  have one_side : (∃ i, d i = 1) ∨ ∃ j, e j = 1 := by
    by_contra! h
    have hl := twice_support_le_of_no_leaf d h.1
    have hr := twice_support_le_of_no_leaf e h.2
    omega
  have paired (i : L) (j : R) (hi : 0 < d i) (hj : 0 < e j)
      (h : (d i = 1 ∧ 1 < e j) ∨ (1 < d i ∧ e j = 1)) :
      (d i = 1 ∨ e j = 1) ∧ K ≤ supportCount (lowerAt d i) + supportCount (lowerAt e j) := by
    have hl := support_lowerAt d i hi
    have hr := support_lowerAt e j hj
    rcases h with ⟨hl', hr'⟩ | ⟨hl', hr'⟩
    · simp [hl', Nat.ne_of_gt hr'] at hl hr
      exact ⟨Or.inl hl', by omega⟩
    · simp [Nat.ne_of_gt hl', hr'] at hl hr
      exact ⟨Or.inr hr', by omega⟩
  by_cases hp : ∃ i j, d i = 1 ∧ 1 < e j
  · obtain ⟨i, j, hi, hj⟩ := hp
    have hh := paired i j (by omega) (by omega) (Or.inl ⟨hi, hj⟩)
    exact ⟨i, j, by omega, by omega, hh.1, Or.inr hh.2⟩
  by_cases hp' : ∃ i j, 1 < d i ∧ e j = 1
  · obtain ⟨i, j, hi, hj⟩ := hp'
    have hh := paired i j (by omega) (by omega) (Or.inr ⟨hi, hj⟩)
    exact ⟨i, j, by omega, by omega, hh.1, Or.inr hh.2⟩
  have hsmall : (∀ i, d i ≤ 1) ∧ ∀ j, e j ≤ 1 := by
    rcases one_side with ⟨i, hi⟩ | ⟨j, hj⟩
    · have hright (j : R) : e j ≤ 1 := le_of_not_gt fun h => hp ⟨i, j, hi, h⟩
      obtain ⟨j, hj⟩ := someR
      exact ⟨fun i => le_of_not_gt fun h => hp' ⟨i, j, h, by have := hright j; omega⟩, hright⟩
    · have hleft (i : L) : d i ≤ 1 := le_of_not_gt fun h => hp' ⟨i, j, h, hj⟩
      obtain ⟨i, hi⟩ := someL
      exact ⟨hleft, fun j => le_of_not_gt fun h => hp ⟨i, j, by have := hleft i; omega, h⟩⟩
  obtain ⟨i, hi⟩ := someL
  obtain ⟨j, hj⟩ := someR
  have hi' : d i = 1 := by have := hsmall.1 i; omega
  have hj' : e j = 1 := by have := hsmall.2 j; omega
  refine ⟨i, j, hi, hj, Or.inl hi', ?_⟩
  have hl := support_lowerAt d i hi
  have hr := support_lowerAt e j hj
  simp [hi', hj', support_eq_of_small d hsmall.1, support_eq_of_small e hsmall.2, hd, he] at hl hr
  omega

private theorem realize_bipartite_forest [Fintype L] [Fintype R]
    (K : ℕ) (d : L → ℕ) (e : R → ℕ)
    (hd : ∑ i, d i = K) (he : ∑ j, e j = K)
    (hbudget : K = 0 ∨ K + 1 ≤ supportCount d + supportCount e) :
    ∃ E : Finset (L × R), E.card = K ∧ (bipartiteGraph E).IsAcyclic ∧
      (∀ i, leftDegree E i = d i) ∧ (∀ j, rightDegree E j = e j) := by
  induction K generalizing d e with
  | zero =>
    have hh : bipartiteGraph (∅ : Finset (L × R)) = ⊥ := by
      ext a b
      cases a <;> cases b <;> simp [bipartiteGraph]
    refine ⟨∅, rfl, hh.symm ▸ SimpleGraph.isAcyclic_bot, fun i => ?_, fun j => ?_⟩
    · simpa [leftDegree] using (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hd i (Finset.mem_univ i) |>.symm
    · simpa [rightDegree] using (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp he j (Finset.mem_univ j) |>.symm
  | succ K ih =>
    have hbudget' := hbudget.resolve_left (Nat.succ_ne_zero K)
    obtain ⟨i, j, hi, hj, hleaf, hbudget'⟩ :=
      choose_leaf_pair d e (Nat.succ_pos K) hd he hbudget'
    have hd' : ∑ x, lowerAt d i x = K := by have := sum_lowerAt d i hi; omega
    have he' : ∑ x, lowerAt e j x = K := by have := sum_lowerAt e j hj; omega
    have hb : K = 0 ∨ K + 1 ≤ supportCount (lowerAt d i) + supportCount (lowerAt e j) := by
      omega
    obtain ⟨E, hcard, hacyc, hL, hR⟩ := ih (lowerAt d i) (lowerAt e j) hd' he' hb
    have hzero : leftDegree E i = 0 ∨ rightDegree E j = 0 := by
      rcases hleaf with h | h
      · exact Or.inl (by simp [hL i, lowerAt, h])
      · exact Or.inr (by simp [hR j, lowerAt, h])
    have hn : (i, j) ∉ E := by
      intro h
      have hLpos : 0 < leftDegree E i := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨h, rfl⟩⟩
      have hRpos : 0 < rightDegree E j := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨h, rfl⟩⟩
      omega
    refine ⟨insert (i, j) E, by rw [Finset.card_insert_of_notMem hn, hcard],
      acyclic_insert_of_leaf E i j hacyc hzero, fun x => ?_, fun x => ?_⟩
    · rw [leftDegree_insert E i j hn, hL]
      by_cases h : x = i
      · subst x
        simp [lowerAt]
        omega
      · simp [lowerAt, Function.update_of_ne h, Ne.symm h]
    · rw [rightDegree_insert E i j hn, hR]
      by_cases h : x = j
      · subst x
        simp [lowerAt]
        omega
      · simp [lowerAt, Function.update_of_ne h, Ne.symm h]

/-- Lemma 2. Each pair in `E` is one simple edge between the two specified sides.
`leftDegree` and `rightDegree` count the corresponding incidences. -/
theorem lemma2_bipartite_forest {p q K : ℕ} (d : Fin p → ℕ) (e : Fin q → ℕ)
    (hdpos : ∀ i, 0 < d i) (hepos : ∀ j, 0 < e j)
    (hd : ∑ i, d i = K) (he : ∑ j, e j = K) (hbudget : K + 1 ≤ p + q) :
    ∃ E : Finset (Fin p × Fin q), E.card = K ∧ (bipartiteGraph E).IsAcyclic ∧
      (∀ i, leftDegree E i = d i) ∧ (∀ j, rightDegree E j = e j) := by
  have hl : supportCount d = p := by simp [supportCount, hdpos]
  have hr : supportCount e = q := by simp [supportCount, hepos]
  exact realize_bipartite_forest K d e hd he (Or.inr (by simpa [hl, hr] using hbudget))

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
