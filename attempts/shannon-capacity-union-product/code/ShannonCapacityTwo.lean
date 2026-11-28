import InfoTheory.Problems.ShannonCapacityUnionProduct
import InfoTheory.Known.ZeroError
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace ShannonCapacityTwo

open InfoTheory InfoTheory.Known

variable {V W : Type*} [Fintype V] [Fintype W]

/-- An edge-preserving map also transfers zero-error codes between the complements.
Injectivity on the code follows from the separating coordinate. -/
theorem capacity_compl_le_of_map {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ a b, G.Adj a b → H.Adj (f a) (f b)) :
    shannonCapacity Gᶜ ≤ shannonCapacity Hᶜ := by
  classical
  refine (shannonCapacity_le_iff Gᶜ).2 fun k hk => ?_
  let mapWord (x : Fin k → V) : Fin k → W := fun i => f (x i)
  obtain ⟨S, hS, hCard⟩ := exists_indepSet_card_eq_indepNumber (strongPower Gᶜ k)
  have hSeparate (x y : Fin k → V) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
      ∃ i, G.Adj (x i) (y i) := by
    by_contra! hn
    apply hS x hx y hy
    refine ⟨hne, fun i => ?_⟩
    by_cases h : x i = y i
    · exact Or.inl h
    · exact Or.inr ((G.compl_adj _ _).2 ⟨h, hn i⟩)
  have hInjective : Set.InjOn mapWord ↑S := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨i, hi⟩ := hSeparate x y hx hy hne
    exact (hf _ _ hi).ne (congrFun hxy i)
  have hImage : IsIndepSet (strongPower Hᶜ k) (S.image mapWord) := by
    intro u hu v hv hadj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i, hi⟩ := hSeparate x y hx hy fun he => hadj.1 (congrArg mapWord he)
    have hEdge := hf _ _ hi
    rcases hadj.2 i with h | h
    · exact hEdge.ne h
    · exact ((H.compl_adj _ _).1 h).2 hEdge
  have hCount : indepNumber (strongPower Gᶜ k) ≤ indepNumber (strongPower Hᶜ k) := by
    rw [← hCard, ← Finset.card_image_of_injOn hInjective]
    exact card_le_indepNumber hImage
  exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hCount) (by positivity)).trans
    (indepNumber_strongPower_rpow_le_shannonCapacity Hᶜ hk)

private theorem capacity_cycle_compl_le_of_closed_walk {G : SimpleGraph V} {v : V}
    (w : Gᶜ.Walk v v) (hLength : 2 ≤ w.length) :
    shannonCapacity (SimpleGraph.cycleGraph w.length)ᶜ ≤ shannonCapacity G := by
  classical
  suffices h : shannonCapacity (SimpleGraph.cycleGraph w.length)ᶜ ≤ shannonCapacity (Gᶜ)ᶜ by
    simpa only [compl_compl] using h
  refine capacity_compl_le_of_map (fun i : Fin w.length => w.getVert i.val) ?_
  let _ : NeZero w.length := ⟨by omega⟩
  have hOne : (1 : Fin w.length).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hStep (i j : Fin w.length) (hj : (j - i).val = 1) :
      Gᶜ.Adj (w.getVert i.val) (w.getVert j.val) := by
    have heq : j - i = 1 := Fin.ext (hj.trans hOne.symm)
    have hji : j = i + 1 := sub_eq_iff_eq_add'.mp heq
    have hVal : j.val = (i.val + 1) % w.length := by rw [hji, Fin.val_add, hOne]
    have hAdj := w.adj_getVert_succ i.isLt
    by_cases h : i.val + 1 < w.length
    · rw [Nat.mod_eq_of_lt h] at hVal
      simpa only [hVal] using hAdj
    · have hLast : i.val + 1 = w.length := by have := i.isLt; omega
      rw [hLast, Nat.mod_self] at hVal
      simpa only [hLast, hVal, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero] using hAdj
  intro i j hij
  rcases SimpleGraph.cycleGraph_adj'.mp hij with h | h
  · exact ((Gᶜ).adj_comm _ _).mp (hStep j i h)
  · exact hStep i j h

/-- Bohman and Holzman's strict bound, stated using Mathlib's cycle graph. -/
def OddCycleComplementBound : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → 2 < shannonCapacity (SimpleGraph.cycleGraph n)ᶜ

theorem bipartite_compl_of_capacity_le_two (hOddCycle : OddCycleComplementBound)
    (G : SimpleGraph V) (hCapacity : shannonCapacity G ≤ 2) : Gᶜ.IsBipartite := by
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
  intro v w
  rw [← Nat.not_odd_iff_even]
  intro hOdd
  have hNotOne : w.length ≠ 1 := by
    intro h
    have hAdj := w.adj_getVert_succ (i := 0) (by omega)
    have hEnd : w.getVert 1 = v := by simpa only [h] using w.getVert_length
    exact (Gᶜ).loopless.irrefl v (by simpa only [SimpleGraph.Walk.getVert_zero, hEnd] using hAdj)
  have hLength : 3 ≤ w.length := by
    have := Nat.odd_iff.mp hOdd
    omega
  exact (not_lt_of_ge hCapacity)
    ((hOddCycle w.length hLength hOdd).trans_le (capacity_cycle_compl_le_of_closed_walk w (by omega)))

private theorem capacity_le_of_clique_fibers {A B : Type*} [Fintype A] [Fintype B]
    {G : SimpleGraph A} (f : A → B)
    (hf : ∀ x y, f x = f y → x = y ∨ G.Adj x y) :
    shannonCapacity G ≤ Fintype.card B := by
  classical
  refine (shannonCapacity_le_iff G).2 fun k hk => ?_
  obtain ⟨S, hS, hCard⟩ := exists_indepSet_card_eq_indepNumber (strongPower G k)
  have hInjective : Set.InjOn (fun x : Fin k → A => f ∘ x) ↑S := by
    intro x hx y hy hxy
    by_contra hne
    exact hS x hx y hy ⟨hne, fun i => hf _ _ (congrFun hxy i)⟩
  have hCount := Finset.card_le_card_of_injOn (fun x : Fin k → A => f ∘ x)
    (t := (Finset.univ : Finset (Fin k → B)))
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hInjective
  rw [hCard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hCount
  have hCast : (indepNumber (strongPower G k) : ℝ) ≤ (Fintype.card B : ℝ) ^ k := by
    exact_mod_cast hCount
  calc
    _ ≤ ((Fintype.card B : ℝ) ^ k) ^ ((1 : ℝ) / k) :=
      Real.rpow_le_rpow (by positivity) hCast (by positivity)
    _ = _ := by rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) hk.ne'

omit [Fintype V] in
private theorem same_color_confusable {G : SimpleGraph V} {A : Type*} (f : Gᶜ.Coloring A)
    (x y : V) (heq : f x = f y) : x = y ∨ G.Adj x y := by
  classical
  by_contra! h
  exact f.valid ((G.compl_adj _ _).2 h) heq

theorem capacity_le_two_of_bipartite_compl (G : SimpleGraph V) (h : Gᶜ.IsBipartite) :
    shannonCapacity G ≤ 2 := by
  obtain ⟨f⟩ := h
  simpa using capacity_le_of_clique_fibers (fun v => f v) (same_color_confusable f)

/-- Capacity at most two is equivalent to two-colorability of the complement. -/
theorem capacity_le_two_iff_bipartite_compl (hOddCycle : OddCycleComplementBound)
    (G : SimpleGraph V) : shannonCapacity G ≤ 2 ↔ Gᶜ.IsBipartite :=
  ⟨bipartite_compl_of_capacity_le_two hOddCycle G, capacity_le_two_of_bipartite_compl G⟩

theorem union_le_four_of_bipartite_complements (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : Gᶜ.IsBipartite) (hH : Hᶜ.IsBipartite) :
    shannonCapacity (disjointUnionGraph G H) ≤ 4 := by
  obtain ⟨f⟩ := hG
  obtain ⟨g⟩ := hH
  have h := capacity_le_of_clique_fibers (G := disjointUnionGraph G H)
    (Sum.map (fun v => f v) (fun w => g w)) (by
      rintro (u | u) (v | v) huv
      · rcases same_color_confusable f u v (Sum.inl.inj huv) with h | h
        · exact Or.inl (congrArg Sum.inl h)
        · exact Or.inr h
      · simp at huv
      · simp at huv
      · rcases same_color_confusable g u v (Sum.inr.inj huv) with h | h
        · exact Or.inl (congrArg Sum.inr h)
        · exact Or.inr h)
  norm_num [Fintype.card_sum] at h ⊢
  exact h

/-- The frozen catalog's inner uniform bound at `C = 2`, from the published odd-cycle theorem. -/
theorem union_bound_at_two (hOddCycle : OddCycleComplementBound) (m n : ℕ)
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (hG : shannonCapacity G ≤ 2) (hH : shannonCapacity H ≤ 2) :
    shannonCapacity (disjointUnionGraph G H) ≤ 4 :=
  union_le_four_of_bipartite_complements G H
    (bipartite_compl_of_capacity_le_two hOddCycle G hG)
    (bipartite_compl_of_capacity_le_two hOddCycle H hH)

private theorem capacity_bot (A : Type*) [Fintype A] :
    shannonCapacity (⊥ : SimpleGraph A) = Fintype.card A := by
  apply le_antisymm (shannonCapacity_le_card _)
  apply le_trans _ (le_shannonCapacity (⊥ : SimpleGraph A))
  have h : IsIndepSet (⊥ : SimpleGraph A) Finset.univ := fun _ _ _ _ h => h
  exact_mod_cast (Finset.card_univ.trans_le (card_le_indepNumber h))

/-- Two edgeless two-vertex graphs attain the constant four. -/
theorem union_bound_at_two_sharp :
    shannonCapacity (⊥ : SimpleGraph (Fin 2)) = 2 ∧
      shannonCapacity (disjointUnionGraph (⊥ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2))) = 4 := by
  have hUnion : disjointUnionGraph (⊥ : SimpleGraph (Fin 2))
      (⊥ : SimpleGraph (Fin 2)) = ⊥ := by
    ext u v
    cases u <;> cases v <;> rfl
  rw [hUnion, capacity_bot, capacity_bot]
  norm_num [Fintype.card_sum]

/-! ### Multiplicativity from a clique partition -/

omit [Fintype V] [Fintype W] in
private theorem strong_product_words_adj (G : SimpleGraph V) (H : SimpleGraph W)
    {k : ℕ} (x y : Fin k → V × W) :
    (strongPower (strongProd G H) k).Adj x y ↔
      x ≠ y ∧ (∀ i, (x i).1 = (y i).1 ∨ G.Adj (x i).1 (y i).1) ∧
        (∀ i, (x i).2 = (y i).2 ∨ H.Adj (x i).2 (y i).2) := by
  classical
  change (x ≠ y ∧ ∀ i, x i = y i ∨ (strongProd G H).Adj (x i) (y i)) ↔ _
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun i => ?_, fun i => ?_⟩
    · rcases h i with he | he
      · exact Or.inl (congrArg Prod.fst he)
      · exact he.2.1
    · rcases h i with he | he
      · exact Or.inl (congrArg Prod.snd he)
      · exact he.2.2
  · rintro ⟨hne, hg, hh⟩
    refine ⟨hne, fun i => ?_⟩
    by_cases he : x i = y i
    · exact Or.inl he
    · exact Or.inr ⟨he, hg i, hh i⟩

private theorem product_power_upper (G : SimpleGraph V) (H : SimpleGraph W)
    {q : ℕ} (color : V → Fin q)
    (hColor : ∀ a b, color a = color b → a = b ∨ G.Adj a b) (k : ℕ) :
    indepNumber (strongPower (strongProd G H) k) ≤ q ^ k * indepNumber (strongPower H k) := by
  classical
  obtain ⟨S, hS, hSc⟩ := exists_indepSet_card_eq_indepNumber (strongPower (strongProd G H) k)
  let labels (x : Fin k → V × W) : Fin k → Fin q := fun i => color (x i).1
  let project (x : Fin k → V × W) : Fin k → W := fun i => (x i).2
  have hFiber (a : Fin k → Fin q) :
      (S.filter fun x => labels x = a).card ≤ indepNumber (strongPower H k) := by
    let F := S.filter fun x => labels x = a
    have hLift (x y : Fin k → V × W) (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y)
        (hh : ∀ i, project x i = project y i ∨ H.Adj (project x i) (project y i)) : False := by
      obtain ⟨hxS, hxa⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyS, hya⟩ := Finset.mem_filter.mp hy
      exact hS x hxS y hyS ((strong_product_words_adj G H x y).2
        ⟨hne, fun i => hColor _ _ (congrFun (hxa.trans hya.symm) i), hh⟩)
    have hInjective : Set.InjOn project ↑F := by
      intro x hx y hy hProj
      by_contra hne
      exact hLift x y hx hy hne (fun i => Or.inl (congrFun hProj i))
    have hIndependent : IsIndepSet (strongPower H k) (F.image project) := by
      intro x hx y hy hadj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hLift u v hu hv (fun eq => hadj.1 (congrArg project eq)) hadj.2
    change F.card ≤ _
    rw [← Finset.card_image_of_injOn hInjective]
    exact card_le_indepNumber hIndependent
  have hPartition := Finset.card_eq_sum_card_fiberwise (s := S)
    (t := (Finset.univ : Finset (Fin k → Fin q))) (f := labels)
    (fun _ _ => Finset.mem_univ _)
  rw [← hSc, hPartition]
  calc
    _ ≤ ∑ _ : Fin k → Fin q, indepNumber (strongPower H k) :=
      Finset.sum_le_sum (fun a _ => hFiber a)
    _ = _ := by simp

private theorem product_power_lower (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    indepNumber G ^ k * indepNumber (strongPower H k) ≤
      indepNumber (strongPower (strongProd G H) k) := by
  classical
  obtain ⟨S, hS, hSc⟩ := exists_indepSet_card_eq_indepNumber G
  obtain ⟨T, hT, hTc⟩ := exists_indepSet_card_eq_indepNumber (strongPower H k)
  let join (p : (Fin k → S) × (Fin k → W)) : Fin k → V × W :=
    fun i => ((p.1 i : V), p.2 i)
  have hJoin : Function.Injective join := by
    intro x y heq
    apply Prod.ext
    · funext i
      exact Subtype.ext (congrArg Prod.fst (congrFun heq i))
    · funext i
      exact congrArg Prod.snd (congrFun heq i)
  let paired := (Finset.univ : Finset (Fin k → S)) ×ˢ T
  have hPaired : paired.card = indepNumber G ^ k * indepNumber (strongPower H k) := by
    simp [paired, hSc, hTc]
  rw [← hPaired, ← Finset.card_image_of_injective _ hJoin]
  apply card_le_indepNumber
  intro x hx y hy hadj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hne, hg, hh⟩ := (strong_product_words_adj G H (join u) (join v)).1 hadj
  have hFirst (i : Fin k) : (u.1 i : V) = (v.1 i : V) := by
    rcases hg i with he | he
    · exact he
    · exact (hS _ (u.1 i).property _ (v.1 i).property he).elim
  have hSecond : u.2 ≠ v.2 := by
    intro he
    exact hne (funext fun i => Prod.ext (hFirst i) (congrFun he i))
  exact hT _ (Finset.mem_product.mp hu).2 _ (Finset.mem_product.mp hv).2 ⟨hSecond, hh⟩

/-- Multiplicativity when one factor has a clique partition with as many parts as its
independence number. -/
theorem product_capacity_of_clique_partition (G : SimpleGraph V) (H : SimpleGraph W) [Nonempty V]
    (color : V → Fin (indepNumber G))
    (hColor : ∀ a b, color a = color b → a = b ∨ G.Adj a b) :
    shannonCapacity (strongProd G H) = shannonCapacity G * shannonCapacity H := by
  have hG : shannonCapacity G = indepNumber G :=
    le_antisymm (by simpa using capacity_le_of_clique_fibers color hColor) (le_shannonCapacity G)
  have hPos : (0 : ℝ) < indepNumber G := by
    exact_mod_cast (one_le_indepNumber G)
  have hTerm (k : ℕ) (hk : 0 < k) :
      (indepNumber (strongPower (strongProd G H) k) : ℝ) ^ ((1 : ℝ) / k) =
        (indepNumber G : ℝ) * (indepNumber (strongPower H k) : ℝ) ^ ((1 : ℝ) / k) := by
    have hPower := le_antisymm (product_power_upper G H color hColor k) (product_power_lower G H k)
    rw [hPower, Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity), one_div,
      Real.pow_rpow_inv_natCast (by positivity) hk.ne']
  rw [hG]
  apply le_antisymm
  · refine (shannonCapacity_le_iff _).2 fun k hk => ?_
    rw [hTerm k hk]
    exact mul_le_mul_of_nonneg_left (indepNumber_strongPower_rpow_le_shannonCapacity H hk) hPos.le
  · have hCap : shannonCapacity H ≤ shannonCapacity (strongProd G H) / indepNumber G := by
      refine (shannonCapacity_le_iff H).2 fun k hk => (le_div_iff₀ hPos).2 ?_
      rw [mul_comm, ← hTerm k hk]
      exact indepNumber_strongPower_rpow_le_shannonCapacity (strongProd G H) hk
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hPos).1 hCap)

private theorem exists_clique_partition_of_capacity_le_two [Nonempty V]
    (hOddCycle : OddCycleComplementBound) (G : SimpleGraph V) (hCapacity : shannonCapacity G ≤ 2) :
    ∃ f : V → Fin (indepNumber G), ∀ a b, f a = f b → a = b ∨ G.Adj a b := by
  classical
  have hLower := one_le_indepNumber G
  have hUpper : indepNumber G ≤ 2 := by
    exact_mod_cast (le_shannonCapacity G).trans hCapacity
  have hCases : indepNumber G = 1 ∨ indepNumber G = 2 := by omega
  rcases hCases with hOne | hTwo
  · rw [hOne]
    refine ⟨fun _ => 0, fun a b _ => ?_⟩
    by_contra! h
    have hPair : IsIndepSet G ({a, b} : Finset V) := by
      intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.loopless.irrefl _
      · exact h.2
      · exact fun hadj => h.2 ((G.adj_comm _ _).mp hadj)
      · exact G.loopless.irrefl _
    have hPairCard := card_le_indepNumber hPair
    rw [Finset.card_pair h.1, hOne] at hPairCard
    omega
  · rw [hTwo]
    obtain ⟨f⟩ := bipartite_compl_of_capacity_le_two hOddCycle G hCapacity
    exact ⟨f, same_color_confusable f⟩

/-- A factor of capacity at most two multiplies exactly with every second graph. -/
theorem product_capacity_of_capacity_le_two [Nonempty V] (hOddCycle : OddCycleComplementBound)
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : shannonCapacity G ≤ 2) :
    shannonCapacity (strongProd G H) = shannonCapacity G * shannonCapacity H := by
  obtain ⟨f, hf⟩ := exists_clique_partition_of_capacity_le_two hOddCycle G hG
  exact product_capacity_of_clique_partition G H f hf

/-! ### Additivity from a clique partition -/

private theorem indep_power_le_capacity_pow (H : SimpleGraph W) (k : ℕ) :
    (indepNumber (strongPower H k) : ℝ) ≤ shannonCapacity H ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [indepNumber_strongPower_zero]
  have h := pow_le_pow_left₀ (by positivity)
    (indepNumber_strongPower_rpow_le_shannonCapacity H hk) k
  rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne'] at h
  exact h

private theorem sum_capacity_pattern_weights {A : Type*} [Fintype A] [DecidableEq A] (b : ℝ) (k : ℕ) :
    (∑ a : Fin k → A ⊕ Unit, b ^ Fintype.card {i : Fin k // a i = Sum.inr ()}) =
      ((Fintype.card A : ℝ) + b) ^ k := by
  classical
  let weight : A ⊕ Unit → ℝ := Sum.elim (fun _ => 1) (fun _ => b)
  have hEach (a : Fin k → A ⊕ Unit) :
      b ^ Fintype.card {i : Fin k // a i = Sum.inr ()} = ∏ i, weight (a i) := by
    rw [Fintype.card_subtype, ← Finset.prod_const, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    cases a i <;> simp [weight]
  simp_rw [hEach]
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (A ⊕ Unit)))
    (fun _ a => weight a)
  rw [Fintype.piFinset_univ] at h
  simpa [Fintype.sum_sum_type, weight] using h.symm

omit [Fintype V] in
private theorem union_power_fiber_le (G : SimpleGraph V) (H : SimpleGraph W) [Nonempty W]
    {q k : ℕ} (color : V → Fin q)
    (hColor : ∀ a b, color a = color b → a = b ∨ G.Adj a b)
    (S : Finset (Fin k → V ⊕ W)) (hS : IsIndepSet (strongPower (disjointUnionGraph G H) k) S)
    (a : Fin k → Fin q ⊕ Unit) :
    (S.filter (fun x => Sum.elim (Sum.inl ∘ color) (fun _ => Sum.inr ()) ∘ x = a)).card ≤
      indepNumber (strongPower H (Fintype.card {i : Fin k // a i = Sum.inr ()})) := by
  classical
  let label : V ⊕ W → Fin q ⊕ Unit := Sum.elim (Sum.inl ∘ color) (fun _ => Sum.inr ())
  let F := S.filter (fun x => label ∘ x = a)
  let J := {i : Fin k // a i = Sum.inr ()}
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let select : V ⊕ W → W := Sum.elim (fun _ => Classical.choice ‹Nonempty W›) id
  let project (x : Fin k → V ⊕ W) (j : Fin (Fintype.card J)) : W :=
    select (x (e.symm j).val)
  have hLift (x y : Fin k → V ⊕ W) (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y)
      (hh : ∀ j, project x j = project y j ∨ H.Adj (project x j) (project y j)) : False := by
    obtain ⟨hxS, hxa⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hya⟩ := Finset.mem_filter.mp hy
    refine hS x hxS y hyS ⟨hne, fun i => ?_⟩
    have hLabels : label (x i) = label (y i) := congrFun (hxa.trans hya.symm) i
    have hxi : label (x i) = a i := congrFun hxa i
    cases hx' : x i with
    | inl v =>
      cases hy' : y i with
      | inl w =>
        simp [hx', hy', label] at hLabels
        rcases hColor _ _ hLabels with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simpa [hx', hy', disjointUnionGraph] using h)
      | inr _ => simp [hx', hy', label] at hLabels
    | inr v =>
      cases hy' : y i with
      | inl _ => simp [hx', hy', label] at hLabels
      | inr w =>
        have hi : a i = Sum.inr () := by simpa [hx', label] using hxi.symm
        have hp := hh (e ⟨i, hi⟩)
        simp only [project, Equiv.symm_apply_apply, hx', hy', select, Sum.elim_inr, id_eq] at hp
        rcases hp with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simpa [hx', hy', disjointUnionGraph] using h)
  have hInjective : Set.InjOn project ↑F := by
    intro x hx y hy hProj
    by_contra hne
    exact hLift x y hx hy hne (fun i => Or.inl (congrFun hProj i))
  have hIndependent : IsIndepSet (strongPower H (Fintype.card J)) (F.image project) := by
    intro x hx y hy hadj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact hLift u v hu hv (fun eq => hadj.1 (congrArg project eq)) hadj.2
  change F.card ≤ _
  rw [← Finset.card_image_of_injOn hInjective]
  exact card_le_indepNumber hIndependent

/-- An alphabet with a clique partition contributes at most its number of parts to union capacity. -/
theorem union_capacity_le_of_clique_partition (G : SimpleGraph V) (H : SimpleGraph W) [Nonempty W]
    {q : ℕ} (color : V → Fin q)
    (hColor : ∀ a b, color a = color b → a = b ∨ G.Adj a b) :
    shannonCapacity (disjointUnionGraph G H) ≤ (q : ℝ) + shannonCapacity H := by
  classical
  refine (shannonCapacity_le_iff _).2 fun k hk => ?_
  obtain ⟨S, hS, hSc⟩ := exists_indepSet_card_eq_indepNumber
    (strongPower (disjointUnionGraph G H) k)
  let tags (x : Fin k → V ⊕ W) := Sum.elim (Sum.inl ∘ color) (fun _ => Sum.inr ()) ∘ x
  have hPartition := Finset.card_eq_sum_card_fiberwise (s := S)
    (t := (Finset.univ : Finset (Fin k → Fin q ⊕ Unit))) (f := tags)
    (fun _ _ => Finset.mem_univ _)
  have hCount : (indepNumber (strongPower (disjointUnionGraph G H) k) : ℝ) ≤
      ((q : ℝ) + shannonCapacity H) ^ k := by
    rw [← hSc, hPartition, Nat.cast_sum]
    calc
      _ ≤ ∑ a : Fin k → Fin q ⊕ Unit,
          shannonCapacity H ^ Fintype.card {i : Fin k // a i = Sum.inr ()} := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hFiber := union_power_fiber_le G H color hColor S hS a
        exact (Nat.cast_le.2 hFiber).trans (indep_power_le_capacity_pow H _)
      _ = _ := by simpa using sum_capacity_pattern_weights (A := Fin q) (shannonCapacity H) k
  calc
    _ ≤ (((q : ℝ) + shannonCapacity H) ^ k) ^ ((1 : ℝ) / k) :=
      Real.rpow_le_rpow (by positivity) hCount (by positivity)
    _ = _ := by
      rw [one_div]
      exact Real.pow_rpow_inv_natCast (add_nonneg (Nat.cast_nonneg _) (shannonCapacity_nonneg H)) hk.ne'

private theorem union_power_lower_sum (G : SimpleGraph V) (H : SimpleGraph W)
    [Nonempty V] [DecidableEq V]
    (S : Finset V) (hS : IsIndepSet G S) (k : ℕ) :
    (∑ a : Fin k → S ⊕ Unit,
      indepNumber (strongPower H (Fintype.card {i : Fin k // a i = Sum.inr ()}))) ≤
      indepNumber (strongPower (disjointUnionGraph G H) k) := by
  classical
  let Tags := Fin k → S ⊕ Unit
  let J (a : Tags) := {i : Fin k // a i = Sum.inr ()}
  let slots (a : Tags) : J a ≃ Fin (Fintype.card (J a)) := Fintype.equivFin (J a)
  let Payload (a : Tags) := Fin (Fintype.card (J a)) → W
  let left (a : Tags) (i : Fin k) : V :=
    Sum.elim Subtype.val (fun _ => Classical.choice ‹Nonempty V›) (a i)
  let word (a : Tags) (w : Payload a) (i : Fin k) : V ⊕ W :=
    if hi : a i = Sum.inr () then Sum.inr (w (slots a ⟨i, hi⟩))
    else Sum.inl (left a i)
  have hLeft (a : Tags) (w : Payload a) (i : Fin k) (v : S) (hi : a i = Sum.inl v) :
      word a w i = Sum.inl v.val := by simp [word, left, hi]
  have hRight (a : Tags) (w : Payload a) (i : Fin k) (hi : a i = Sum.inr ()) :
      word a w i = Sum.inr (w (slots a ⟨i, hi⟩)) := by simp [word, hi]
  have hAtSlot (a : Tags) (w : Payload a) (j : Fin (Fintype.card (J a))) :
      word a w ((slots a).symm j).val = Sum.inr (w j) := by
    simpa only [Subtype.coe_eta, Equiv.apply_symm_apply] using
      hRight a w ((slots a).symm j).val ((slots a).symm j).property
  have hSameTag (a b : Tags) (x : Payload a) (y : Payload b)
      (h : ∀ i, word a x i = word b y i ∨ (disjointUnionGraph G H).Adj (word a x i) (word b y i)) :
      a = b := by
    funext i
    have hi := h i
    cases ha : a i with
    | inl u =>
      rw [hLeft a x i u ha] at hi
      cases hb : b i with
      | inl v =>
        rw [hLeft b y i v hb] at hi
        rcases hi with he | had
        · simpa using Subtype.ext (Sum.inl.inj he)
        · exact (hS _ u.property _ v.property had).elim
      | inr v =>
        cases v
        rw [hRight b y i hb] at hi
        simp [disjointUnionGraph] at hi
    | inr u =>
      cases u
      rw [hRight a x i ha] at hi
      cases hb : b i with
      | inl v =>
        rw [hLeft b y i v hb] at hi
        simp [disjointUnionGraph] at hi
      | inr v =>
        cases v
        rfl
  have hWitness (a : Tags) := exists_indepSet_card_eq_indepNumber
    (strongPower H (Fintype.card (J a)))
  choose code hCode hSize using hWitness
  let combined := (Finset.univ : Finset Tags).sigma code
  let build (p : Sigma Payload) : Fin k → V ⊕ W := word p.1 p.2
  have hBuild : Function.Injective build := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    have ht := hSameTag a b x y (fun i => Or.inl (congrFun he i))
    subst b
    have hp : x = y := by
      funext j
      have hp := congrFun he ((slots a).symm j).val
      change word a x ((slots a).symm j).val = word a y ((slots a).symm j).val at hp
      rw [hAtSlot, hAtSlot] at hp
      exact Sum.inr.inj hp
    subst y
    rfl
  have hCard : combined.card = ∑ a : Tags, indepNumber (strongPower H (Fintype.card (J a))) := by
    simp [combined, Finset.card_sigma, hSize]
  change (∑ a : Tags, indepNumber (strongPower H (Fintype.card (J a)))) ≤ _
  rw [← hCard, ← Finset.card_image_of_injective _ hBuild]
  apply card_le_indepNumber
  intro u hu v hv hadj
  obtain ⟨⟨a,x⟩, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨⟨b,y⟩, hy, rfl⟩ := Finset.mem_image.mp hv
  have ht := hSameTag a b x y hadj.2
  subst b
  have hxy : x ≠ y := fun he => hadj.1 (congrArg (word a) he)
  apply hCode a _ (Finset.mem_sigma.mp hx).2 _ (Finset.mem_sigma.mp hy).2
  refine ⟨hxy, fun j => ?_⟩
  have hi := hadj.2 ((slots a).symm j).val
  change word a x ((slots a).symm j).val = word a y ((slots a).symm j).val ∨
    (disjointUnionGraph G H).Adj (word a x ((slots a).symm j).val)
      (word a y ((slots a).symm j).val) at hi
  rw [hAtSlot, hAtSlot] at hi
  simpa [disjointUnionGraph] using hi

private theorem repeated_power_le (H : SimpleGraph W) [Nonempty W] (m j : ℕ) :
    indepNumber (strongPower H m) ^ (j / m) ≤ indepNumber (strongPower H j) := by
  have hRepeat (t : ℕ) :
      indepNumber (strongPower H m) ^ t ≤ indepNumber (strongPower H (m * t)) := by
    induction t with
    | zero => simp [indepNumber_strongPower_zero]
    | succ t ht =>
      rw [pow_succ, Nat.mul_succ]
      exact (Nat.mul_le_mul_right _ ht).trans (indepNumber_strongPower_add_ge H _ _)
  have hRest : 1 ≤ indepNumber (strongPower H (j % m)) := one_le_indepNumber _
  calc
    _ ≤ indepNumber (strongPower H (m * (j / m))) := hRepeat _
    _ ≤ indepNumber (strongPower H (m * (j / m))) * indepNumber (strongPower H (j % m)) := by
      simpa using Nat.mul_le_mul_left (indepNumber (strongPower H (m * (j / m)))) hRest
    _ ≤ indepNumber (strongPower H (m * (j / m) + j % m)) :=
      indepNumber_strongPower_add_ge H _ _
    _ = _ := by rw [Nat.add_comm, Nat.mod_add_div]

/-- A maximum independent alphabet for the first factor contributes its cardinality to
the disjoint-union capacity. -/
theorem union_capacity_ge_indep_add (G : SimpleGraph V) (H : SimpleGraph W)
    [Nonempty V] [Nonempty W] :
    (indepNumber G : ℝ) + shannonCapacity H ≤ shannonCapacity (disjointUnionGraph G H) := by
  classical
  let B := shannonCapacity (disjointUnionGraph G H)
  have hB : 0 < B := zero_lt_one.trans_le (one_le_shannonCapacity _)
  suffices h : shannonCapacity H ≤ B - indepNumber G by linarith
  refine (shannonCapacity_le_iff H).2 fun m hm => ?_
  let c : ℝ := indepNumber (strongPower H m)
  let r : ℝ := c ^ ((1 : ℝ) / m)
  have hc : 1 ≤ c := by
    dsimp [c]
    exact_mod_cast one_le_indepNumber (strongPower H m)
  have hr : 1 ≤ r := by
    have hPow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hc
      (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    simpa [r] using hPow
  have hrPow : r ^ m = c := by
    change (c ^ ((1 : ℝ) / m)) ^ m = c
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (by linarith) hm.ne'
  have hRate (j : ℕ) : r ^ j ≤ c * (indepNumber (strongPower H j) : ℝ) := by
    have hd := Nat.mod_add_div j m
    have hl := Nat.mod_lt j hm
    have hLength : j ≤ m * (j / m + 1) := by rw [Nat.mul_succ]; omega
    calc
      _ ≤ r ^ (m * (j / m + 1)) := pow_le_pow_right₀ hr hLength
      _ = c * c ^ (j / m) := by rw [pow_mul, hrPow, pow_succ, mul_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        dsimp [c]
        exact_mod_cast repeated_power_le H m j
  obtain ⟨S, hS, hSc⟩ := exists_indepSet_card_eq_indepNumber G
  have hPower (k : ℕ) : ((indepNumber G : ℝ) + r) ^ k ≤ c * B ^ k := by
    calc
      _ = ∑ a : Fin k → S ⊕ Unit, r ^ Fintype.card {i : Fin k // a i = Sum.inr ()} := by
        symm
        simpa [hSc] using sum_capacity_pattern_weights (A := S) r k
      _ ≤ ∑ a : Fin k → S ⊕ Unit,
          c * (indepNumber (strongPower H (Fintype.card {i : Fin k // a i = Sum.inr ()})) : ℝ) :=
        Finset.sum_le_sum (fun _ _ => hRate _)
      _ ≤ c * (indepNumber (strongPower (disjointUnionGraph G H) k) : ℝ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast union_power_lower_sum G H S hS k)
          (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (indep_power_le_capacity_pow _ _) (by linarith)
  change r ≤ B - indepNumber G
  by_contra! hTooLarge
  have hRatio : 1 < ((indepNumber G : ℝ) + r) / B := (lt_div_iff₀ hB).2 (by linarith)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c hRatio
  rw [div_pow] at hk
  exact (not_lt_of_ge ((div_le_iff₀ (pow_pos hB k)).2 (hPower k))) hk

/-- The union is additive when one factor has capacity at most two. -/
theorem union_capacity_of_capacity_le_two [Nonempty V] [Nonempty W]
    (hOddCycle : OddCycleComplementBound) (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : shannonCapacity G ≤ 2) :
    shannonCapacity (disjointUnionGraph G H) = shannonCapacity G + shannonCapacity H := by
  obtain ⟨f, hf⟩ := exists_clique_partition_of_capacity_le_two hOddCycle G hG
  have hCap : shannonCapacity G = indepNumber G :=
    le_antisymm (by simpa using capacity_le_of_clique_fibers f hf) (le_shannonCapacity G)
  rw [hCap]
  exact le_antisymm (union_capacity_le_of_clique_partition G H f hf) (union_capacity_ge_indep_add G H)

end ShannonCapacityTwo

#print axioms ShannonCapacityTwo.capacity_compl_le_of_map
#print axioms ShannonCapacityTwo.bipartite_compl_of_capacity_le_two
#print axioms ShannonCapacityTwo.union_bound_at_two
#print axioms ShannonCapacityTwo.union_bound_at_two_sharp
#print axioms ShannonCapacityTwo.product_capacity_of_clique_partition
#print axioms ShannonCapacityTwo.product_capacity_of_capacity_le_two
#print axioms ShannonCapacityTwo.union_capacity_le_of_clique_partition
#print axioms ShannonCapacityTwo.union_capacity_of_capacity_le_two
#print axioms ShannonCapacityTwo.union_capacity_ge_indep_add
