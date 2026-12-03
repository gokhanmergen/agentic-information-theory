module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.Tree

@[expose] public section

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {H A : Type*} {a₀ : A}

/-- A tree segment shortcut. The nodes `u` and `v` carry the same action and
the same hypothesis set, `u` precedes `v`, and `p` is the immediate predecessor of `v`
with the same hypothesis set. -/
structure ShortcutAt (t : TreeTopology H A a₀) (u p v : ℕ) : Prop where
  notRoot : v ≠ 0
  distinct : u ≠ v
  predDistinct : p ≠ v
  sameAction : t.action u = t.action v
  sameHypotheses : ∀ i, u ∈ t.path i ↔ v ∈ t.path i
  earlier : ∀ i, v ∈ t.path i → u ∈ (t.path i).takeWhile (· ≠ v)
  predSameHypotheses : ∀ i, p ∈ t.path i ↔ v ∈ t.path i
  immediate : ∀ i, v ∈ t.path i → ∃ l r, t.path i = l ++ p :: v :: r

private theorem filter_remove_eq (v : ℕ) (l : List ℕ) (h : v ∉ l) :
    l.filter (· ≠ v) = l := by
  apply List.filter_eq_self.mpr
  intro n hn
  simpa using fun he : n = v => h (he ▸ hn)

private theorem reinsert_filtered (t : TreeTopology H A a₀) {u p v : ℕ}
    (h : ShortcutAt t u p v) (i : H) :
    ((t.path i).filter (· ≠ v)).flatMap (fun n => if n = p then [p, v] else [n]) = t.path i := by
  have hflat (l : List ℕ) (hp : p ∉ l) :
      l.flatMap (fun n => if n = p then [p, v] else [n]) = l := by
    induction l with
    | nil => simp
    | cons n l ih =>
      have hn : n ≠ p := fun he => hp (he ▸ List.mem_cons_self ..)
      simp [hn, ih (fun h => hp (List.mem_cons_of_mem _ h))]
  by_cases hv : v ∈ t.path i
  · obtain ⟨l, r, he⟩ := h.immediate i hv
    have hnd := t.simple i
    rw [he, List.nodup_append] at hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    have hpl : p ∉ l := fun hpl => hnd.2.2 p hpl p (by simp) rfl
    have hvl : v ∉ l := fun hvl => hnd.2.2 v hvl v (by simp) rfl
    have hpr := hnd.2.1.1.2
    have hvr := hnd.2.1.2.1
    rw [he, List.filter_append, filter_remove_eq _ _ hvl]
    have hf : (p :: v :: r).filter (· ≠ v) = p :: r := by
      rw [List.filter_cons_of_pos (by simpa using h.predDistinct),
        List.filter_cons_of_neg (by simp), filter_remove_eq _ _ hvr]
    rw [hf, List.flatMap_append, hflat l hpl]
    simp [hflat r hpr]
  · rw [filter_remove_eq _ _ hv, hflat _ (fun hp => hv ((h.predSameHypotheses i).mp hp))]

/-- Remove the later node, attaching each of its children to its predecessor. -/
def shortcutTopology (t : TreeTopology H A a₀) {u p v : ℕ} (h : ShortcutAt t u p v) :
    TreeTopology H A a₀ where
  action := t.action
  path i := (t.path i).filter (· ≠ v)
  root := by
    intro i
    have hr := t.root i
    cases hp : t.path i with
    | nil => simp [hp] at hr
    | cons n l =>
      have hn : n = 0 := by simpa [hp] using hr
      simp [hn, h.notRoot.symm]
  initial := t.initial
  simple i := (t.simple i).filter _
  ancestry := by
    intro i j n hi hj
    have hni := List.mem_of_mem_filter hi
    have hnj := List.mem_of_mem_filter hj
    have hnv : n ≠ v := by simpa using (List.mem_filter.mp hi).2
    have he : (fun a : ℕ => !decide (a ≠ v) || decide (a ≠ n)) = (fun a => decide (a ≠ n)) := by
      funext a
      by_cases h : a = n <;> simp_all
    simp only [List.takeWhile_filter, he, t.ancestry i j n hni hnj]
  leaf := by
    intro i j hp
    have hf := hp.flatMap (fun n => if n = p then [p, v] else [n])
    rw [reinsert_filtered t h, reinsert_filtered t h] at hf
    exact congrArg (List.filter (· ≠ v)) (t.leaf i j hf)

private theorem observable_branch_iff (test : ℕ → Prop) (l r : List ℕ) :
    ObservableBranch test l r ↔
      l = r ∨ ∃ pre n ls rs, l = pre ++ n :: ls ∧ r = pre ++ n :: rs ∧ test n := by
  induction l generalizing r with
  | nil =>
    cases r <;> simp [ObservableBranch]
  | cons a l ih =>
    cases r with
    | nil => simp [ObservableBranch]
    | cons b r =>
      constructor
      · rintro ⟨rfl, h⟩
        rcases h with hn | h
        · exact Or.inr ⟨[], a, l, r, rfl, rfl, hn⟩
        · rcases (ih r).mp h with he | ⟨pre, n, ls, rs, hl, hr, hn⟩
          · exact Or.inl (congrArg (List.cons a) he)
          · exact Or.inr ⟨a :: pre, n, ls, rs, by simp [hl], by simp [hr], hn⟩
      · rintro (he | ⟨pre, n, ls, rs, hl, hr, hn⟩)
        · rcases List.cons.inj he with ⟨rfl, h⟩
          exact ⟨rfl, Or.inr ((ih _).mpr (Or.inl h))⟩
        · cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hl hr
            exact ⟨hl.1.trans hr.1.symm, Or.inl (hl.1.symm ▸ hn)⟩
          | cons c pre =>
            simp only [List.cons_append, List.cons.injEq] at hl hr
            exact ⟨hl.1.trans hr.1.symm,
              Or.inr ((ih _).mpr (Or.inr ⟨pre, n, ls, rs, hl.2, hr.2, hn⟩))⟩

private theorem shortcut_observable {D : A → H → H → ℝ}
    (t : AdaptiveTree D a₀) {u p v : ℕ} (h : ShortcutAt t.topology u p v) (i j : H) :
    ObservableBranch (fun n => 0 < D ((shortcutTopology t.topology h).action n) i j)
      ((shortcutTopology t.topology h).path i) ((shortcutTopology t.topology h).path j) := by
  change ObservableBranch (fun n => 0 < D (t.topology.action n) i j)
    ((t.topology.path i).filter (· ≠ v)) ((t.topology.path j).filter (· ≠ v))
  rw [observable_branch_iff]
  rcases (observable_branch_iff _ _ _).mp (t.observable i j) with he |
    ⟨pre, n, ls, rs, hi, hj, hdist⟩
  · exact Or.inl (congrArg _ he)
  · by_cases hn : n = v
    · subst n
      have hv : v ∈ t.topology.path i := by simp [hi]
      have hu := h.earlier i hv
      have hpre : v ∉ pre := by
        have hnd := t.topology.simple i
        rw [hi, List.nodup_append] at hnd
        exact fun h => hnd.2.2 v h v (by simp) rfl
      rw [hi, List.takeWhile_append_of_pos (fun n hn => by
        simpa using fun he : n = v => hpre (he ▸ hn))] at hu
      simp at hu
      obtain ⟨l, r, rfl⟩ := List.append_of_mem hu
      have hh : 0 < D (t.topology.action u) i j := h.sameAction.symm ▸ hdist
      exact Or.inr ⟨l.filter (· ≠ v), u,
        (r ++ v :: ls).filter (· ≠ v), (r ++ v :: rs).filter (· ≠ v),
        by simp [hi, List.append_assoc, h.distinct],
        by simp [hj, List.append_assoc, h.distinct], hh⟩
    · exact Or.inr ⟨pre.filter (· ≠ v), n, ls.filter (· ≠ v), rs.filter (· ≠ v),
        by simp [hi, hn], by simp [hj, hn], hdist⟩

private theorem sum_single_bump (l : List ℕ) (hl : l.Nodup) (u : ℕ) (b : ℝ) :
    (l.map (fun n => if n = u then b else 0)).sum = if u ∈ l then b else 0 := by
  induction l with
  | nil => simp
  | cons n l ih =>
    obtain ⟨hn, hnd⟩ := List.nodup_cons.mp hl
    by_cases he : n = u
    · subst n
      simp [ih hnd, hn]
    · simp [ih hnd, he, Ne.symm he]

private theorem erase_sum (l : List ℕ) (hl : l.Nodup) (v : ℕ) (f : ℕ → ℝ) :
    (l.map f).sum = ((l.filter (· ≠ v)).map f).sum + (if v ∈ l then f v else 0) := by
  induction l with
  | nil => simp
  | cons n l ih =>
    obtain ⟨hn, hnd⟩ := List.nodup_cons.mp hl
    by_cases he : n = v
    · subst n
      have hf : (v :: l).filter (· ≠ v) = l := by
        rw [List.filter_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
        exact filter_remove_eq v l hn
      rw [hf]
      simp [add_comm]
    · simp [ih hnd, he, Ne.symm he, add_assoc]

private theorem shortcut_integral {D : A → H → H → ℝ} (t : AdaptiveTree D a₀) {u p v : ℕ}
    (h : ShortcutAt t.topology u p v) (i : H) (f : A → ℝ) :
    (((t.topology.path i).filter (· ≠ v)).map fun n =>
      (t.dwell n + (if n = u then t.dwell v else 0)) * f (t.topology.action n)).sum =
      ((t.topology.path i).map fun n => t.dwell n * f (t.topology.action n)).sum := by
  let l := t.topology.path i
  let k := l.filter (· ≠ v)
  have hbump (n : ℕ) : (if n = u then t.dwell v else 0) * f (t.topology.action n) =
      if n = u then t.dwell v * f (t.topology.action u) else 0 := by
    by_cases h : n = u <;> simp [h]
  change (k.map fun n => (t.dwell n + (if n = u then t.dwell v else 0)) *
    f (t.topology.action n)).sum = _
  have hmem : u ∈ k ↔ v ∈ l := by
    simpa [k, h.distinct] using h.sameHypotheses i
  simp only [add_mul, hbump, List.sum_map_add]
  rw [sum_single_bump k ((t.topology.simple i).filter _)]
  simpa only [hmem, h.sameAction] using
    (erase_sum l (t.topology.simple i) v (fun n => t.dwell n * f (t.topology.action n))).symm

private theorem switchCost_shortcut (c : A → A → ℝ) (hc : ∀ a b, 0 ≤ c a b)
    (htri : ∀ a b d, c a d ≤ c a b + c b d) (a b d : A) (l r : List A) :
    directedSwitchCost c a (l ++ b :: r) ≤ directedSwitchCost c a (l ++ b :: d :: r) := by
  induction l generalizing a with
  | nil =>
    cases r with
    | nil => simpa [directedSwitchCost] using hc b d
    | cons e r =>
      simp only [List.nil_append, directedSwitchCost]
      linarith [htri b d e]
  | cons e l ih =>
    simp only [List.cons_append, directedSwitchCost]
    exact add_le_add_right (ih e) _

/-- One paper shortcut, with the sampling part and every KL accumulation preserved,
and with the directed switching cost weakly decreased on every path. -/
theorem adaptive_tree_shortcut {D : A → H → H → ℝ} (t : AdaptiveTree D a₀)
    {u p v : ℕ} (h : ShortcutAt t.topology u p v) (s : A → ℝ)
    (c : A → A → ℝ) (hc : ∀ a b, 0 ≤ c a b)
    (htri : ∀ a b d, c a d ≤ c a b + c b d) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ t' : AdaptiveTree D a₀, t'.topology = shortcutTopology t.topology h ∧
      ∀ i, t'.cost s c κ i ≤ t.cost s c κ i := by
  let t' : AdaptiveTree D a₀ :=
    { topology := shortcutTopology t.topology h
      dwell := fun n => t.dwell n + (if n = u then t.dwell v else 0)
      nonnegative := fun n => add_nonneg (t.nonnegative n) (by
        split <;> first | exact t.nonnegative _ | exact le_rfl)
      observable := shortcut_observable t h
      feasible := fun i j hij => by
        rw [show (((shortcutTopology t.topology h).path i).map fun n =>
          (t.dwell n + (if n = u then t.dwell v else 0)) *
            D ((shortcutTopology t.topology h).action n) i j).sum =
          ((t.topology.path i).map fun n => t.dwell n * D (t.topology.action n) i j).sum from
          shortcut_integral t h i (fun a => D a i j)]
        exact t.feasible i j hij }
  refine ⟨t', rfl, fun i => ?_⟩
  have hsample := shortcut_integral t h i s
  have hsample' : (((t'.topology.path i).map fun n =>
      s (t'.topology.action n) * t'.dwell n).sum) =
      ((t.topology.path i).map fun n => s (t.topology.action n) * t.dwell n).sum := by
    simp_rw [mul_comm (s _)]
    exact hsample
  unfold AdaptiveTree.cost
  rw [hsample']
  apply add_le_add_right (mul_le_mul_of_nonneg_left ?_ hκ)
  change directedSwitchCost c a₀ (((t.topology.path i).filter (· ≠ v)).map t.topology.action) ≤
    directedSwitchCost c a₀ ((t.topology.path i).map t.topology.action)
  by_cases hv : v ∈ t.topology.path i
  · obtain ⟨l, r, he⟩ := h.immediate i hv
    have hnd := t.topology.simple i
    rw [he, List.nodup_append] at hnd
    have hvl : v ∉ l := fun hvl => hnd.2.2 v hvl v (by simp) rfl
    have hvr : v ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp hnd.2.1).2).1
    rw [he, List.filter_append, filter_remove_eq _ _ hvl]
    have hf : (p :: v :: r).filter (· ≠ v) = p :: r := by
      rw [List.filter_cons_of_pos (by simpa using h.predDistinct),
        List.filter_cons_of_neg (by simp), filter_remove_eq _ _ hvr]
    simp only [hf, List.map_append, List.map_cons]
    exact switchCost_shortcut c hc htri a₀ _ _ _ _
  · rw [filter_remove_eq _ _ hv]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
