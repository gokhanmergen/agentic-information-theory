import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.BalancedUnion
import InfoTheory.Problems.ShannonCapacityUnionProduct

/-! Uniform boundedness in the strong product and disjoint union are equivalent. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known

variable {V W : Type*} [Fintype V] [Fintype W]

private theorem union_power_le_twice_tags [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (n : ℕ) :
    indepNumber (strongPower (disjointUnionGraph G H) n) ≤
      2 ^ n * indepNumber (strongPower (strongProd G H) n) := by
  classical
  let v₀ : V := Classical.choice ‹Nonempty V›
  let w₀ : W := Classical.choice ‹Nonempty W›
  let tag : V ⊕ W → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let pad : V ⊕ W → V × W := Sum.elim (fun v => (v, w₀)) (fun w => (v₀, w))
  have reflects (x y : V ⊕ W) (ht : tag x = tag y)
      (hp : pad x = pad y ∨ (strongProd G H).Adj (pad x) (pad y)) :
      x = y ∨ (disjointUnionGraph G H).Adj x y := by
    cases x <;> cases y
    · rcases hp with he | ha
      · exact Or.inl (congrArg Sum.inl (congrArg Prod.fst he))
      · exact ha.2.1.imp (congrArg Sum.inl) id
    · cases ht
    · cases ht
    · rcases hp with he | ha
      · exact Or.inl (congrArg Sum.inr (congrArg Prod.snd he))
      · exact ha.2.2.imp (congrArg Sum.inr) id
  obtain ⟨S, hS, hc⟩ := exists_indepSet_card_eq_indepNumber (strongPower (disjointUnionGraph G H) n)
  let tags (x : Fin n → V ⊕ W) : Fin n → Bool := fun i => tag (x i)
  let lift (x : Fin n → V ⊕ W) : Fin n → V × W := fun i => pad (x i)
  let fiber (t : Fin n → Bool) := S.filter fun x => tags x = t
  have separate {t : Fin n → Bool} {x y : Fin n → V ⊕ W}
      (hx : x ∈ fiber t) (hy : y ∈ fiber t) (hne : x ≠ y)
      (hclose : ∀ i, lift x i = lift y i ∨ (strongProd G H).Adj (lift x i) (lift y i)) :
      False := by
    obtain ⟨hxS, hxT⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hyT⟩ := Finset.mem_filter.mp hy
    exact hS x hxS y hyS ⟨hne, fun i =>
      reflects (x i) (y i) (congrFun (hxT.trans hyT.symm) i) (hclose i)⟩
  have hFiber (t : Fin n → Bool) :
      (fiber t).card ≤ indepNumber (strongPower (strongProd G H) n) := by
    have hinj : Set.InjOn lift (fiber t : Set (Fin n → V ⊕ W)) := by
      intro x hx y hy he
      by_contra hne
      exact separate hx hy hne (fun i => Or.inl (congrFun he i))
    rw [← Finset.card_image_of_injOn hinj]
    apply card_le_indepNumber
    intro x hx y hy ha
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact separate hx' hy' (fun he => ha.1 (congrArg lift he)) ha.2
  rw [← hc]
  calc
    _ = ∑ t : Fin n → Bool, (fiber t).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _t : Fin n → Bool, indepNumber (strongPower (strongProd G H) n) :=
      Finset.sum_le_sum (fun _ _ => hFiber _)
    _ = _ := by simp [Fintype.card_fun]

/-- Sending the component tag and a padded product codeword loses at most a factor of two. -/
theorem capacity_union_le_twice_product [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    shannonCapacity (disjointUnionGraph G H) ≤ 2 * shannonCapacity (strongProd G H) := by
  apply capacity_le_of_power_bound _ (mul_nonneg (by norm_num) (shannonCapacity_nonneg _))
  intro n _
  rw [mul_pow]
  calc
    _ ≤ (2 : ℝ) ^ n * (indepNumber (strongPower (strongProd G H) n) : ℝ) := by
      exact_mod_cast union_power_le_twice_tags G H n
    _ ≤ _ := mul_le_mul_of_nonneg_left (indep_power_le_capacity_pow _ _) (by positivity)

/-- Pointwise-in-`C` equivalence between uniform union boundedness and uniform product boundedness. -/
theorem uniform_boundedness_equiv_at (C : ℝ) :
    (∃ B : ℝ, ∀ m n : ℕ, ∀ (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      0 < m → 0 < n → shannonCapacity G ≤ C → shannonCapacity H ≤ C →
        shannonCapacity (disjointUnionGraph G H) ≤ B) ↔
    (∃ B : ℝ, ∀ m n : ℕ, ∀ (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      0 < m → 0 < n → shannonCapacity G ≤ C → shannonCapacity H ≤ C →
        shannonCapacity (strongProd G H) ≤ B) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨(max B 0) ^ 2 / 4, fun m n G H hm hn hG hH => ?_⟩
    letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hu := twice_sqrt_product_le_union G H
    have hp := (hu.trans (hB m n G H hm hn hG hH)).trans (le_max_left B 0)
    have hs := Real.sq_sqrt (shannonCapacity_nonneg (strongProd G H))
    have hq := pow_le_pow_left₀ (show 0 ≤ (2 : ℝ) * Real.sqrt (shannonCapacity (strongProd G H)) by positivity) hp 2
    nlinarith
  · rintro ⟨B, hB⟩
    refine ⟨2 * B, fun m n G H hm hn hG hH => ?_⟩
    letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact (capacity_union_le_twice_product G H).trans
      (mul_le_mul_of_nonneg_left (hB m n G H hm hn hG hH) (by norm_num))

/-- The frozen union boundedness problem is equivalent to uniform product boundedness. -/
theorem uniform_boundedness_equiv :
    Problems.ShannonCapacityUnionProduct.Statement ↔
      ∀ C : ℝ, ∃ B : ℝ, ∀ m n : ℕ, ∀ (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
        0 < m → 0 < n → shannonCapacity G ≤ C → shannonCapacity H ≤ C →
          shannonCapacity (strongProd G H) ≤ B :=
  forall_congr' uniform_boundedness_equiv_at

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
