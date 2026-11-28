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

end ShannonCapacityTwo

#print axioms ShannonCapacityTwo.capacity_compl_le_of_map
#print axioms ShannonCapacityTwo.bipartite_compl_of_capacity_le_two
#print axioms ShannonCapacityTwo.union_bound_at_two
#print axioms ShannonCapacityTwo.union_bound_at_two_sharp
