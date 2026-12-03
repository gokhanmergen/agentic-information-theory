module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.Depth
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

open scoped BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {H A : Type*} {a₀ : A}

private theorem mem_nodes_iff [Fintype H] (t : TreeTopology H A a₀) (u : ℕ) :
    u ∈ t.nodes ↔ ∃ i, u ∈ t.path i := by
  simp [TreeTopology.nodes]

private theorem finite_root_renaming [Fintype H] [Nonempty H] (t : TreeTopology H A a₀) :
    ∃ e : Equiv.Perm ℕ, e 0 = 0 ∧ ∀ u ∈ t.nodes, e u < t.nodes.card := by
  classical
  let s := t.nodes
  have hmem : 0 ∈ s := by
    let i : H := Classical.choice inferInstance
    obtain ⟨r, hr⟩ := List.head?_eq_some_iff.mp (t.root i)
    exact (mem_nodes_iff t 0).mpr ⟨i, by simp [hr]⟩
  have hpos := Finset.card_pos.mpr ⟨0, hmem⟩
  let e₀ := (s.orderIsoOfFin rfl).toEquiv
  let e₁ : s ≃ {u : ℕ // u < s.card} := e₀.symm.trans Fin.equivSubtype
  have hz : e₀ ⟨0, hpos⟩ = ⟨0, hmem⟩ := by
    apply Subtype.ext
    change s.orderEmbOfFin rfl ⟨0, hpos⟩ = 0
    rw [Finset.orderEmbOfFin_zero rfl hpos]
    exact Nat.eq_zero_of_le_zero (Finset.min'_le _ _ hmem)
  refine ⟨e₁.extendSubtype, ?_, fun u hu => e₁.extendSubtype_mem u hu⟩
  rw [Equiv.extendSubtype_apply_of_mem e₁ 0 hmem]
  change (e₀.symm ⟨0, hmem⟩).val = 0
  rw [← hz, Equiv.symm_apply_apply]

private theorem takeWhile_map_perm (e : Equiv.Perm ℕ) (l : List ℕ) (u : ℕ) :
    (l.map e).takeWhile (· ≠ e u) = (l.takeWhile (· ≠ u)).map e := by
  have hp : ((fun v : ℕ => decide (v ≠ e u)) ∘ e) = (fun v => decide (v ≠ u)) := by
    funext v
    simp
  rw [List.takeWhile_map, hp]

private theorem observable_map_perm (e : Equiv.Perm ℕ) (test : ℕ → Prop)
    (l r : List ℕ) :
    ObservableBranch (fun u => test (e.symm u)) (l.map e) (r.map e) ↔
      ObservableBranch test l r := by
  induction l generalizing r with
  | nil => cases r <;> simp [ObservableBranch]
  | cons u l ih =>
    cases r <;> simp [ObservableBranch, ih]

private theorem observable_mono_on {v w : ℕ → Prop} (l r : List ℕ)
    (h : ∀ u ∈ l, v u → w u) (hb : ObservableBranch v l r) :
    ObservableBranch w l r := by
  induction l generalizing r with
  | nil => cases r <;> simp [ObservableBranch] at hb ⊢
  | cons u l ih =>
    cases r with
    | nil => simp [ObservableBranch] at hb
    | cons n r =>
      obtain ⟨hun, hd | ht⟩ := hb
      · exact ⟨hun, Or.inl (h u (by simp) hd)⟩
      · exact ⟨hun, Or.inr (ih r (fun v hv => h v (List.mem_cons_of_mem _ hv)) ht)⟩

/-- A finite presentation of bounded topologies, after renaming used nodes.
Labels on unused indices outside the bound are fixed to the initial action. -/
def BoundedTopology (H A : Type*) (a₀ : A) (depth nodeBound : ℕ) :=
  {t : TreeTopology H A a₀ //
    (∀ i, (t.path i).length ≤ depth) ∧ (∀ i u, u ∈ t.path i → u < nodeBound) ∧
      ∀ u, nodeBound ≤ u → t.action u = a₀}

private theorem topology_fields_injective {t₁ t₂ : TreeTopology H A a₀}
    (ha : t₁.action = t₂.action) (hp : t₁.path = t₂.path) : t₁ = t₂ := by
  cases t₁
  cases t₂
  simp_all

private instance [Fintype H] [Fintype A] (depth nodeBound : ℕ) :
    Finite (BoundedTopology H A a₀ depth nodeBound) := by
  classical
  let encode (t : BoundedTopology H A a₀ depth nodeBound) :
      (Fin nodeBound → A) × (H → Fin depth → Option (Fin (nodeBound + 1))) :=
    (fun u => t.val.action u, fun i j =>
      ((t.val.path i).map (Fin.ofNat (nodeBound + 1)))[j.val]?)
  have mapBack (t : BoundedTopology H A a₀ depth nodeBound) (i : H) :
      ((t.val.path i).map (Fin.ofNat (nodeBound + 1))).map Fin.val = t.val.path i := by
    calc
      _ = (t.val.path i).map id := by
        rw [List.map_map]
        apply List.map_congr_left
        intro u hmem
        exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (t.property.2.1 i u hmem))
      _ = _ := List.map_id _
  apply Finite.of_injective encode
  intro t₁ t₂ he
  apply Subtype.ext
  apply topology_fields_injective
  · funext u
    by_cases hu : u < nodeBound
    · exact congrArg (fun e => e.1 ⟨u, hu⟩) he
    · rw [t₁.property.2.2 u (Nat.le_of_not_gt hu), t₂.property.2.2 u (Nat.le_of_not_gt hu)]
  · funext i
    apply List.ext_getElem?'
    intro j hj
    have hjd : j < depth := hj.trans_le (max_le (t₁.property.1 i) (t₂.property.1 i))
    have h := congrArg (fun e => e.2 i ⟨j, hjd⟩) he
    change ((t₁.val.path i).map (Fin.ofNat (nodeBound + 1)))[j]? =
      ((t₂.val.path i).map (Fin.ofNat (nodeBound + 1)))[j]? at h
    simpa only [← List.getElem?_map, mapBack] using congrArg (Option.map Fin.val) h

private theorem tree_relabel_bounded [Fintype H] {D : A → H → H → ℝ}
    (t : AdaptiveTree D a₀) {depth nodeBound : ℕ} (hd : ∀ i, (t.topology.path i).length ≤ depth)
    (e : Equiv.Perm ℕ) (he : e 0 = 0)
    (hf : ∀ i u, u ∈ t.topology.path i → e u < nodeBound)
    (hroot : 0 < nodeBound) (s : A → ℝ) (c : A → A → ℝ) (κ : ℝ) :
    ∃ t' : AdaptiveTree D a₀,
      (∃ b : BoundedTopology H A a₀ depth nodeBound, t'.topology = b.val) ∧
      ∀ i, t'.cost s c κ i = t.cost s c κ i := by
  let action (u : ℕ) := if u < nodeBound then t.topology.action (e.symm u) else a₀
  let top : TreeTopology H A a₀ :=
    { action
      path := fun i => (t.topology.path i).map e
      root := fun i => by rw [List.head?_map, t.topology.root i]; simp [he]
      initial := by
        have he' : e.symm 0 = 0 := e.symm_apply_eq.mpr he.symm
        simp [action, hroot, he', t.topology.initial]
      simple := fun i => (t.topology.simple i).map e.injective
      ancestry := by
        intro i j u hi hj
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
        obtain ⟨w, hw, hwv⟩ := List.mem_map.mp hj
        rw [e.injective hwv] at hw
        rw [takeWhile_map_perm, takeWhile_map_perm, t.topology.ancestry i j v hv hw]
      leaf := fun i j h => by
        have h' := (List.prefix_map_iff_of_injective e.injective).mp h
        exact congrArg (List.map e) (t.topology.leaf i j h') }
  have haction (i : H) (u : ℕ) (hu : u ∈ t.topology.path i) :
      action (e u) = t.topology.action u := by
    simp [action, hf i u hu]
  have hactionOn (i : H) (u : ℕ) (hu : u ∈ (t.topology.path i).map e) :
      action u = t.topology.action (e.symm u) := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    simpa using haction i v hv
  have hobservable (i j : H) : ObservableBranch (fun u => 0 < D (action u) i j)
      (top.path i) (top.path j) := by
    have hp := (observable_map_perm e (fun u => 0 < D (t.topology.action u) i j) _ _).mpr
      (t.observable i j)
    change ObservableBranch (fun u => 0 < D (action u) i j)
      ((t.topology.path i).map e) ((t.topology.path j).map e)
    exact observable_mono_on _ _ (fun u hu h => by
      simpa only [hactionOn i u hu] using h) hp
  let t' : AdaptiveTree D a₀ :=
    { topology := top
      dwell := t.dwell ∘ e.symm
      nonnegative := fun u => t.nonnegative (e.symm u)
      observable := hobservable
      feasible := fun i j hij => by
        change 1 ≤ (((t.topology.path i).map e).map (fun u =>
          t.dwell (e.symm u) * D (action u) i j)).sum
        rw [List.map_map, List.map_congr_left (g := fun u => t.dwell u * D (t.topology.action u) i j)
          (fun u hu => by simp [haction i u hu])]
        exact t.feasible i j hij }
  refine ⟨t', ⟨⟨top, ?_, ?_, ?_⟩, rfl⟩, fun i => ?_⟩
  · simpa [top] using hd
  · intro i u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact hf i v hv
  · intro u hu
    simp [top, action, not_lt.mpr hu]
  · unfold AdaptiveTree.cost
    change (((t.topology.path i).map e).map (fun u => s (action u) * t.dwell (e.symm u))).sum +
      κ * directedSwitchCost c a₀ (((t.topology.path i).map e).map action) = _
    rw [List.map_map, List.map_map,
      List.map_congr_left (g := fun u => s (t.topology.action u) * t.dwell u)
        (fun u hu => by simp [haction i u hu]),
      List.map_congr_left (f := action ∘ e) (g := t.topology.action) (fun u hu => haction i u hu)]

private theorem bounded_representative [Fintype H] [Nonempty H] [Fintype A]
    {D : A → H → H → ℝ} (t : AdaptiveTree D a₀) (s : A → ℝ) (c : A → A → ℝ)
    (hc : ∀ a b, 0 ≤ c a b) (htri : ∀ a b d, c a d ≤ c a b + c b d)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ t' : AdaptiveTree D a₀, (∀ i, t'.cost s c κ i ≤ t.cost s c κ i) ∧
      ∃ b : BoundedTopology H A a₀ (Fintype.card H * Fintype.card A)
        (Fintype.card H * (Fintype.card H * Fintype.card A)), t'.topology = b.val := by
  obtain ⟨p, hp, _, hd⟩ := tree_canonical_depth t s c hc htri κ hκ
  obtain ⟨e, he, hef⟩ := finite_root_renaming p.topology
  have hn : p.topology.nodes.card ≤ Fintype.card H * (Fintype.card H * Fintype.card A) := by
    simpa [TreeTopology.nodes] using
      (Finset.card_biUnion_le_card_mul Finset.univ (fun i => (p.topology.path i).toFinset)
        (Fintype.card H * Fintype.card A) fun i _ => by
          simpa [List.toFinset_card_of_nodup (p.topology.simple i)] using hd i)
  have hf i u (hu : u ∈ p.topology.path i) := (hef u ((mem_nodes_iff p.topology u).2 ⟨i, hu⟩)).trans_le hn
  have hroot : 0 < Fintype.card H * (Fintype.card H * Fintype.card A) := by
    have : Nonempty A := ⟨a₀⟩
    exact Nat.mul_pos Fintype.card_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  obtain ⟨q, hbound, hq⟩ := tree_relabel_bounded p hd e he hf hroot s c κ
  exact ⟨q, fun i => (hq i).le.trans (hp i), hbound⟩

def AdaptiveTree.bayesCost [Fintype H] {D : A → H → H → ℝ}
    (t : AdaptiveTree D a₀) (prior : H → ℝ) (s : A → ℝ) (c : A → A → ℝ) (κ : ℝ) : ℝ :=
  ∑ i, prior i * t.cost s c κ i

private theorem sum_path_eq_subtype_sum [Fintype H] (t : TreeTopology H A a₀)
    (i : H) (f : ℕ → ℝ) :
    ((t.path i).map f).sum =
      ∑ u : t.nodes, if u.val ∈ t.path i then f u.val else 0 := by
  classical
  rw [← List.sum_toFinset _ (t.simple i)]
  change _ = ∑ u ∈ t.nodes.attach, if u.val ∈ t.path i then f u.val else 0
  rw [Finset.sum_attach t.nodes (fun u : ℕ => if u ∈ t.path i then f u else 0), ← Finset.sum_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun hu => ⟨(mem_nodes_iff t u).2 ⟨i, hu⟩, hu⟩, And.right⟩

private theorem dwell_dose_as_path [Fintype H] (t : TreeTopology H A a₀)
    (D : A → H → H → ℝ) (d : ℕ → ℝ) (i j : H) (hne : i ≠ j) :
    dose (t.dwellCoefficient D) (fun u => d u) ⟨(i,j), hne⟩ =
      ((t.path i).map fun u => d u * D (t.action u) i j).sum := by
  rw [sum_path_eq_subtype_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [TreeTopology.dwellCoefficient, ite_mul, zero_mul]
  rw [mul_comm (D _ _ _) (d u)]

private theorem bayes_cost_eq_sample_add_switch [Fintype H] {D : A → H → H → ℝ}
    (t : AdaptiveTree D a₀) (prior : H → ℝ) (s : A → ℝ) (c : A → A → ℝ) (κ : ℝ) :
    t.bayesCost prior s c κ =
      sampleObjective (t.topology.dwellObjective prior s) (fun u => t.dwell u) +
        ∑ i, prior i * (κ * directedSwitchCost c a₀ ((t.topology.path i).map t.topology.action)) := by
  classical
  unfold AdaptiveTree.bayesCost AdaptiveTree.cost
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  simp_rw [sum_path_eq_subtype_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  unfold TreeTopology.dwellObjective
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all [mul_assoc]

/-- Every feasible topology admits a cost-minimizing dwell vector.
The objective splits into the covering LP objective and a fixed switch cost. -/
theorem tree_minimum_on_topology [Fintype H] {D : A → H → H → ℝ}
    (t : AdaptiveTree D a₀) (prior : H → ℝ) (s : A → ℝ) (c : A → A → ℝ) (κ : ℝ)
    (hp : ∀ i, 0 < prior i) (hs : ∀ a, 0 < s a) :
    ∃ t' : AdaptiveTree D a₀, t'.topology = t.topology ∧
      ∀ t'' : AdaptiveTree D a₀, t''.topology = t.topology →
        t'.bayesCost prior s c κ ≤ t''.bayesCost prior s c κ := by
  classical
  have hfeas (y : AdaptiveTree D a₀) :
      DwellFeasible (y.topology.dwellCoefficient D) (fun u => y.dwell u) := by
    refine ⟨fun u => y.nonnegative u, ?_⟩
    intro ⟨⟨i,j⟩, hij⟩
    rw [dwell_dose_as_path]
    exact y.feasible i j hij
  obtain ⟨x, _, hx, _, hmin, _, _⟩ := tree_dwell_strong_duality t.topology D prior s hp hs ⟨_, hfeas t⟩
  let z (u : ℕ) := if hu : u ∈ t.topology.nodes then x ⟨u, hu⟩ else 0
  have hz : (fun u : t.topology.nodes => z u) = x := by
    funext u
    simp [z, u.property]
  let t' : AdaptiveTree D a₀ :=
    { topology := t.topology
      dwell := z
      nonnegative := fun u => by
        unfold z
        split
        · exact hx.1 _
        · exact le_rfl
      observable := t.observable
      feasible := fun i j hij => by
        rw [← dwell_dose_as_path _ D _ i j hij, hz]
        exact hx.2 ⟨(i,j), hij⟩ }
  refine ⟨t', rfl, fun y hy => ?_⟩
  rw [bayes_cost_eq_sample_add_switch t', bayes_cost_eq_sample_add_switch y]
  have hyFeas := hfeas y
  rw [hy] at hyFeas ⊢
  apply add_le_add_left
  change sampleObjective _ (fun u : t.topology.nodes => z u) ≤ _
  rw [hz]
  exact hmin hyFeas

private theorem observable_same (test : ℕ → Prop) (l : List ℕ) : ObservableBranch test l l := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨rfl, Or.inr ih⟩

/-- Identifiability (A1) guarantees a feasible nonbranching tree: the chain
visits every action and uses a sufficiently large common dwell. -/
theorem tree_exists_of_identifiability [Fintype H] [Fintype A] (D : A → H → H → ℝ)
    (a₀ : A) (hn : ∀ a i j, 0 ≤ D a i j)
    (hsep : ∀ i j, i ≠ j → ∃ a, 0 < D a i j) :
    Nonempty (AdaptiveTree D a₀) := by
  classical
  let n := Fintype.card A
  let e := Fintype.equivFin A
  let action (u : ℕ) : A :=
    if hu : 0 < u ∧ u ≤ n then e.symm ⟨u - 1, by omega⟩ else a₀
  let path := List.range (n + 1)
  let top : TreeTopology H A a₀ :=
    { action := action
      path := fun _ => path
      root := fun _ => by simp [path, List.range_succ_eq_map]
      initial := by simp [action]
      simple := fun _ => List.nodup_range
      ancestry := fun _ _ _ _ _ => rfl
      leaf := fun _ _ _ => rfl }
  let total (k : Competitor H) : ℝ :=
    ∑ u ∈ path.toFinset, D (action u) k.val.1 k.val.2
  have htotal (k : Competitor H) : 0 < total k := by
    obtain ⟨a, ha⟩ := hsep k.val.1 k.val.2 k.property
    let u := (e a).val + 1
    have hu : 0 < u ∧ u ≤ n := ⟨by simp [u], (e a).isLt⟩
    have hm : u ∈ path.toFinset := List.mem_toFinset.mpr (List.mem_range.mpr (by omega))
    have hlabel : action u = a := by
      dsimp only [action]
      rw [dite_eq_left hu]
      have he : (⟨u - 1, by omega⟩ : Fin n) = e a := Fin.ext (by simp [u])
      rw [he, e.symm_apply_apply]
    have hle := Finset.single_le_sum (f := fun v => D (action v) k.val.1 k.val.2)
      (fun v _ => hn (action v) k.val.1 k.val.2) hm
    exact (hlabel.symm ▸ ha).trans_le hle
  let T := ∑ k : Competitor H, (total k)⁻¹
  have hT : 0 ≤ T := Finset.sum_nonneg fun k _ => inv_nonneg.mpr (htotal k).le
  refine ⟨{ topology := top
            dwell := fun _ => T
            nonnegative := fun _ => hT
            observable := fun _ _ => observable_same _ _
            feasible := fun i j hij => ?_ }⟩
  let k : Competitor H := ⟨(i,j), hij⟩
  have hle : (total k)⁻¹ ≤ T :=
    Finset.single_le_sum (fun l _ => inv_nonneg.mpr (htotal l).le) (Finset.mem_univ k)
  change 1 ≤ (path.map fun u => T * D (action u) i j).sum
  rw [← List.sum_toFinset _ List.nodup_range, ← Finset.mul_sum]
  change 1 ≤ T * total k
  calc
    1 = (total k)⁻¹ * total k := (inv_mul_cancel₀ (htotal k).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (htotal k).le

/-- The global Bayesian optimum in Lemma 1 is attained by a finite feasible
tree under identifiability. The comparison ranges over all feasible trees. -/
theorem tree_global_attainment [Fintype H] [Nonempty H] [Fintype A]
    (D : A → H → H → ℝ) (a₀ : A) (hn : ∀ a i j, 0 ≤ D a i j)
    (hsep : ∀ i j, i ≠ j → ∃ a, 0 < D a i j)
    (prior : H → ℝ) (s : A → ℝ) (hp : ∀ i, 0 < prior i) (hs : ∀ a, 0 < s a)
    (c : A → A → ℝ) (hc : ∀ a b, 0 ≤ c a b) (htri : ∀ a b d, c a d ≤ c a b + c b d)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ opt : AdaptiveTree D a₀, IsLeast (Set.range fun t : AdaptiveTree D a₀ =>
      t.bayesCost prior s c κ) (opt.bayesCost prior s c κ) := by
  classical
  let T := BoundedTopology H A a₀ (Fintype.card H * Fintype.card A)
    (Fintype.card H * (Fintype.card H * Fintype.card A))
  let F := {b : T // ∃ t : AdaptiveTree D a₀, t.topology = b.val}
  have hselection (b : F) : ∃ tx : AdaptiveTree D a₀, tx.topology = b.val.val ∧
      ∀ ty : AdaptiveTree D a₀, ty.topology = b.val.val →
        tx.bayesCost prior s c κ ≤ ty.bayesCost prior s c κ := by
    obtain ⟨t, ht⟩ := b.property
    rw [← ht]
    exact tree_minimum_on_topology t prior s c κ hp hs
  choose opt hopt using hselection
  obtain ⟨p⟩ := tree_exists_of_identifiability D a₀ hn hsep
  obtain ⟨p', _, b, hb⟩ := bounded_representative p s c hc htri κ hκ
  let b₀ : F := ⟨b, p', hb⟩
  obtain ⟨b₁, _, hmin⟩ := Set.exists_min_image (Set.univ : Set F)
    (fun b => (opt b).bayesCost prior s c κ) (Set.toFinite _) ⟨b₀, Set.mem_univ _⟩
  refine ⟨opt b₁, ⟨⟨_, rfl⟩, ?_⟩⟩
  rintro z ⟨y, rfl⟩
  obtain ⟨y', hy', b, hb⟩ := bounded_representative y s c hc htri κ hκ
  let b₂ : F := ⟨b, y', hb⟩
  calc
    _ ≤ (opt b₂).bayesCost prior s c κ := hmin b₂ (Set.mem_univ _)
    _ ≤ y'.bayesCost prior s c κ := (hopt b₂).2 y' hb
    _ ≤ y.bayesCost prior s c κ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hy' i) (hp i).le

open Classical in
/-- Lemma 1: canonical path depth and leaf count, global attainment, and
strong duality over every feasible fixed topology. -/
theorem tree_pruning_and_attainment [Fintype H] [Nonempty H] [Fintype A]
    (D : A → H → H → ℝ) (a₀ : A) (hn : ∀ a i j, 0 ≤ D a i j)
    (hsep : ∀ i j, i ≠ j → ∃ a, 0 < D a i j)
    (prior : H → ℝ) (s : A → ℝ) (hp : ∀ i, 0 < prior i) (hs : ∀ a, 0 < s a)
    (c : A → A → ℝ) (hc : ∀ a b, 0 ≤ c a b) (htri : ∀ a b d, c a d ≤ c a b + c b d)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    (∀ t : AdaptiveTree D a₀, ∃ t' : AdaptiveTree D a₀,
      (∀ i, t'.cost s c κ i ≤ t.cost s c κ i) ∧ t'.topology.leaves.card ≤ Fintype.card H ∧
        ∀ i, (t'.topology.path i).length ≤ Fintype.card H * Fintype.card A) ∧
    (∃ opt : AdaptiveTree D a₀, IsLeast (Set.range fun t : AdaptiveTree D a₀ =>
      t.bayesCost prior s c κ) (opt.bayesCost prior s c κ)) ∧
    ∀ t : TreeTopology H A a₀, (∃ x, DwellFeasible (t.dwellCoefficient D) x) →
      ∃ x ν, DwellFeasible (t.dwellCoefficient D) x ∧
        DwellDualFeasible (t.dwellCoefficient D) (t.dwellObjective prior s) ν ∧
        IsMinOn (sampleObjective (t.dwellObjective prior s))
          {y | DwellFeasible (t.dwellCoefficient D) y} x ∧
        IsMaxOn (fun w : Competitor H → ℝ => ∑ k, w k)
          {w | DwellDualFeasible (t.dwellCoefficient D) (t.dwellObjective prior s) w} ν ∧
        sampleObjective (t.dwellObjective prior s) x = ∑ k, ν k :=
  ⟨fun t => tree_canonical_depth t s c hc htri κ hκ,
    tree_global_attainment D a₀ hn hsep prior s hp hs c hc htri κ hκ,
    fun t => tree_dwell_strong_duality t D prior s hp hs⟩

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
