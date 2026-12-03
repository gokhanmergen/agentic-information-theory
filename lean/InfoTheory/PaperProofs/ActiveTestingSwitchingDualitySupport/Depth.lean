module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.Shortcut

@[expose] public section

open scoped BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {H A : Type*} {a₀ : A}

/-- Hypotheses that traverse a node. The count is positive at each used node. -/
def TreeTopology.hypothesesAt [Fintype H] (t : TreeTopology H A a₀) (u : ℕ) : Finset H :=
  Finset.univ.filter fun i => u ∈ t.path i

private theorem takeWhile_node {l pre tail : List ℕ} {u : ℕ}
    (hnd : l.Nodup) (he : l = pre ++ u :: tail) :
    l.takeWhile (· ≠ u) = pre := by
  have hnot : u ∉ pre := by
    rw [he, List.nodup_append] at hnd
    exact fun h => hnd.2.2 u h u (by simp) rfl
  rw [he, List.takeWhile_append_of_pos (fun n hn => by
    simpa using fun he : n = u => hnot (he ▸ hn))]
  simp

private theorem mem_path_of_earlier {t : TreeTopology H A a₀} {i j : H}
    {u v : ℕ} (hvi : v ∈ t.path i) (hvj : v ∈ t.path j)
    (hu : u ∈ (t.path i).takeWhile (· ≠ v)) :
    u ∈ t.path j := by
  rw [t.ancestry i j v hvi hvj] at hu
  exact (List.takeWhile_prefix _).subset hu

private theorem earlier_count_subset [Fintype H] {t : TreeTopology H A a₀} {i : H}
    {u v : ℕ} (hv : v ∈ t.path i) (hu : u ∈ (t.path i).takeWhile (· ≠ v)) :
    t.hypothesesAt v ⊆ t.hypothesesAt u := by
  intro j hj
  simp only [TreeTopology.hypothesesAt, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact mem_path_of_earlier hv hj hu

private theorem two_nodes_ordered {l : List ℕ} (hnd : l.Nodup) {u v : ℕ}
    (hu : u ∈ l) (hv : v ∈ l) (hne : u ≠ v) :
    u ∈ l.takeWhile (· ≠ v) ∨ v ∈ l.takeWhile (· ≠ u) := by
  obtain ⟨pre, tail, he⟩ := List.append_of_mem hu
  rw [he, List.mem_append, List.mem_cons] at hv
  rcases hv with (hv | hv | hv)
  · exact Or.inr (takeWhile_node hnd he ▸ hv)
  · exact (hne hv.symm).elim
  · obtain ⟨pre', tail', htail⟩ := List.append_of_mem hv
    rw [htail, ← List.cons_append, ← List.append_assoc] at he
    rw [takeWhile_node hnd he]
    simp

private theorem shortcut_of_equal_count [Fintype H] {t : TreeTopology H A a₀} {i : H}
    {u v : ℕ} (hv : v ∈ t.path i) (hu : u ∈ (t.path i).takeWhile (· ≠ v))
    (hne : u ≠ v) (ha : t.action u = t.action v)
    (hc : (t.hypothesesAt u).card = (t.hypothesesAt v).card) :
    ∃ p, ShortcutAt t u p v := by
  have hnotroot : v ≠ 0 := by
    rintro rfl
    have hr := t.root i
    cases hp : t.path i with
    | nil => simp [hp] at hr
    | cons n l =>
      have hn : n = 0 := by simpa [hp] using hr
      simp [hp, hn] at hu
  have hsets : t.hypothesesAt v = t.hypothesesAt u :=
    Finset.eq_of_subset_of_card_le (earlier_count_subset hv hu) hc.le
  obtain ⟨pre, tail, he⟩ := List.append_of_mem hv
  have hpre := takeWhile_node (t.simple i) he
  have huPre : u ∈ pre := hpre ▸ hu
  obtain hnil | ⟨left, p, hp⟩ := List.eq_nil_or_concat' pre
  · simp [hnil] at huPre
  have hs : t.path i = left ++ p :: v :: tail := by simp [he, hp, List.append_assoc]
  have hpv : p ≠ v := by
    have hnd := t.simple i
    rw [hs, List.nodup_append] at hnd
    exact fun h => (List.nodup_cons.mp hnd.2.1).1 (by simp [h])
  have hpi : p ∈ t.path i := by simp [hs]
  have hpBefore : p ∈ (t.path i).takeWhile (· ≠ v) := by
    rw [hpre, hp]
    simp
  have hpsub : t.hypothesesAt p ⊆ t.hypothesesAt u := by
    rw [hp, List.mem_append, List.mem_singleton] at huPre
    rcases huPre with hu | rfl
    · apply earlier_count_subset hpi
      rwa [takeWhile_node (t.simple i) hs]
    · exact Finset.Subset.rfl
  have hpSet : t.hypothesesAt p = t.hypothesesAt v :=
    Finset.Subset.antisymm (hpsub.trans hsets.symm.subset) (earlier_count_subset hv hpBefore)
  refine ⟨p, ⟨hnotroot, hne, hpv, ha, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    simpa [TreeTopology.hypothesesAt] using
      (show j ∈ t.hypothesesAt u ↔ j ∈ t.hypothesesAt v by rw [hsets])
  · intro j hj
    rw [← t.ancestry i j v hv hj]
    exact hu
  · intro j
    simpa [TreeTopology.hypothesesAt] using
      (show j ∈ t.hypothesesAt p ↔ j ∈ t.hypothesesAt v by rw [hpSet])
  · intro j hj
    obtain ⟨pre', tail', he'⟩ := List.append_of_mem hj
    have hu := t.ancestry i j v hv hj
    rw [hpre, takeWhile_node (t.simple j) he'] at hu
    refine ⟨left, tail', ?_⟩
    simp [he', ← hu, hp, List.append_assoc]

private theorem overlong_path_has_shortcut [Fintype H] [Fintype A]
    (t : TreeTopology H A a₀) (i : H)
    (hl : Fintype.card H * Fintype.card A < (t.path i).length) :
    ∃ u p v, ShortcutAt t u p v ∧ v ∈ t.path i := by
  classical
  let P := (t.path i).toFinset
  have memPath (u : P) : u.val ∈ t.path i := List.mem_toFinset.mp u.property
  let code : P → Fin (Fintype.card H) × A := fun u =>
    (⟨(t.hypothesesAt u).card - 1, by
      have hi : i ∈ t.hypothesesAt u := by simp [TreeTopology.hypothesesAt, memPath u]
      have hpos := Finset.card_pos.mpr ⟨i, hi⟩
      have hle := Finset.card_le_univ (t.hypothesesAt u)
      omega⟩, t.action u)
  have hn : ¬Function.Injective code := by
    intro hinj
    have hcard := Fintype.card_le_of_injective code hinj
    rw [Fintype.card_coe, Fintype.card_prod] at hcard
    change (t.path i).toFinset.card ≤ _ at hcard
    rw [List.toFinset_card_of_nodup (t.simple i)] at hcard
    exact (not_le_of_gt hl) (by simpa only [Fintype.card_fin] using hcard)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨u, v, he, hne⟩ := hn
  have hu : u.val ∈ t.path i := memPath u
  have hv : v.val ∈ t.path i := memPath v
  have hne' : u.val ≠ v.val := fun h => hne (Subtype.ext h)
  have ha : t.action u.val = t.action v.val := congrArg Prod.snd he
  have hcount : (t.hypothesesAt u).card = (t.hypothesesAt v).card := by
    have huv := congrArg (fun pair : Fin (Fintype.card H) × A => pair.1.val) he
    change (t.hypothesesAt u).card - 1 = (t.hypothesesAt v).card - 1 at huv
    have hpos (w : P) : 0 < (t.hypothesesAt w).card := Finset.card_pos.mpr
      ⟨i, by simp [TreeTopology.hypothesesAt, memPath w]⟩
    have hpu := hpos u
    have hpv := hpos v
    omega
  rcases two_nodes_ordered (t.simple i) hu hv hne' with hb | hb
  · obtain ⟨p, hp⟩ := shortcut_of_equal_count hv hb hne' ha hcount
    exact ⟨u, p, v, hp, hv⟩
  · obtain ⟨p, hp⟩ := shortcut_of_equal_count hu hb hne'.symm ha.symm hcount.symm
    exact ⟨v, p, u, hp, hu⟩

private def totalPathLength [Fintype H] (t : TreeTopology H A a₀) : ℕ :=
  ∑ i, (t.path i).length

/-- Lemma 1's pathwise domination and exact depth bound. A minimum total
path length among all dominating trees excludes any further shortcut. -/
theorem tree_canonical_depth [Fintype H] [Fintype A] {D : A → H → H → ℝ}
    (t : AdaptiveTree D a₀) (s : A → ℝ) (c : A → A → ℝ) (hc : ∀ a b, 0 ≤ c a b)
    (htri : ∀ a b d, c a d ≤ c a b + c b d) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ t' : AdaptiveTree D a₀, (∀ i, t'.cost s c κ i ≤ t.cost s c κ i) ∧
      t'.topology.leaves.card ≤ Fintype.card H ∧
      ∀ i, (t'.topology.path i).length ≤ Fintype.card H * Fintype.card A := by
  classical
  let P (n : ℕ) := ∃ t' : AdaptiveTree D a₀, totalPathLength t'.topology = n ∧
      ∀ i, t'.cost s c κ i ≤ t.cost s c κ i
  have hex : ∃ n, P n := ⟨totalPathLength t.topology, t, rfl, fun _ => le_rfl⟩
  obtain ⟨t', hlen, hcost⟩ := Nat.find_spec hex
  refine ⟨t', hcost, tree_used_leaf_bound t'.topology, fun i => ?_⟩
  by_contra! hlong
  obtain ⟨u, p, v, hcut, hv⟩ := overlong_path_has_shortcut t'.topology i hlong
  obtain ⟨t'', htop, hbetter⟩ := adaptive_tree_shortcut t' hcut s c hc htri κ hκ
  have hsmaller : totalPathLength t''.topology < totalPathLength t'.topology := by
    apply Finset.sum_lt_sum
    · intro j _
      rw [htop]
      exact List.length_filter_le _ _
    · refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [htop]
      exact List.length_filter_lt_length_iff_exists.mpr ⟨v, hv, by simp⟩
  exact (not_le_of_gt (hlen ▸ hsmaller)) (Nat.find_min' hex
    ⟨t'', rfl, fun j => (hbetter j).trans (hcost j)⟩)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
