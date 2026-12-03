import InfoTheory.Bridge.CoverThomas

/-! Entropy identities for a fair revealed selector. These are the
single-letter upper-bound step for the compound counterexample. -/

open scoped BigOperators
open InfoTheory InfoTheory.ProbDist InfoTheory.Bridge

namespace InfoTheory.CompoundWiretapAttempt

variable {A B V Z U : Type*} [Fintype A] [Fintype B] [Fintype V] [Fintype Z] [Fintype U]

private theorem probDist_ext {P Q : ProbDist A}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

/-- Draw a fair selector and then sample from its branch. -/
noncomputable def tagged (P : Fin 2 → ProbDist A) : ProbDist (Fin 2 × A) where
  pmf := fun p => (P p.1).pmf p.2 / 2
  nonneg := fun p => div_nonneg ((P p.1).nonneg p.2) (by norm_num)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_div, ProbDist.sum_one, Fin.sum_univ_two]
    norm_num

theorem negPLogP_half (p : ℝ) (hp : 0 ≤ p) :
    negPLogP (p / 2) = (negPLogP p + p) / 2 := by
  rcases hp.eq_or_lt with h | h
  · simp [← h, negPLogP]
  · have h₁ : ¬ p ≤ 0 := not_le.mpr h
    have h₂ : ¬ p / 2 ≤ 0 := not_le.mpr (by positivity)
    have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    simp only [negPLogP, ite_eq_right h₁, ite_eq_right h₂, log2]
    rw [Real.log_div h.ne' (by norm_num)]
    field_simp [hlog]
    ring

theorem entropy_tagged (P : Fin 2 → ProbDist A) :
    shannonEntropy (tagged P) =
      1 + (shannonEntropy (P 0) + shannonEntropy (P 1)) / 2 := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  simp only [tagged, negPLogP_half _ ((P _).nonneg _), ← Finset.sum_div,
    Finset.sum_add_distrib, ProbDist.sum_one, Fin.sum_univ_two]
  ring

theorem map_tagged (P : Fin 2 → ProbDist A) (f : A → B) :
    (tagged P).map (fun p => (p.1, f p.2)) = tagged (fun s => (P s).map f) := by
  classical
  apply probDist_ext
  intro p
  rcases p with ⟨j,b⟩
  simp only [ProbDist.map, tagged, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single j]
  · simp only [true_and, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp_all
  · intro i _ hi
    simp [hi]
  · simp

theorem map_tagged_forget (P : Fin 2 → ProbDist A) (f : A → B) (Q : ProbDist B)
    (h : ∀ i, (P i).map f = Q) :
    (tagged P).map (fun p => f p.2) = Q := by
  classical
  apply probDist_ext
  intro b
  calc
    _ = ∑ j : Fin 2, ((P j).map f).pmf b / 2 := by
      simp only [ProbDist.map, tagged, Fintype.sum_prod_type, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      split <;> simp_all
    _ = _ := by
      simp [h]
      ring

/-- A branch tag is independent of the pair `(V,U)` if both branches
have the same `(V,U)` law. Under this hypothesis its conditional information
is exactly the average over the two branches. -/
theorem condMutualInfo_tagged
    (P : Fin 2 → ProbDist (V × Z × U)) (Q : ProbDist (V × U))
    (h : ∀ j, (P j).map (fun t => (t.1, t.2.2)) = Q) :
    condMutualInfo ((tagged P).map (fun p => (p.2.1, (p.1, p.2.2.1), p.2.2.2))) =
      (condMutualInfo (P 0) + condMutualInfo (P 1)) / 2 := by
  classical
  let e : (Fin 2 × (V × Z × U)) ≃ (V × (Fin 2 × Z) × U) :=
    { toFun := fun p => (p.2.1, (p.1, p.2.2.1), p.2.2.2)
      invFun := fun t => (t.2.1.1, t.1, t.2.1.2, t.2.2)
      left_inv := by rintro ⟨j,v,z,u⟩; rfl
      right_inv := by rintro ⟨v,⟨j,z⟩,u⟩; rfl }
  let E : (V × (Fin 2 × Z) × U) → (V × U) := fun t => (t.1, t.2.2)
  let F : (V × (Fin 2 × Z) × U) → ((Fin 2 × Z) × U) := fun t => (t.2.1, t.2.2)
  let G : (V × (Fin 2 × Z) × U) → U := fun t => t.2.2
  let f : (V × Z × U) → (Z × U) := fun t => t.2
  let g : (V × Z × U) → U := fun t => t.2.2
  let T := (tagged P).map e
  have h1 : T.map E = Q := by
    dsimp only [T]
    rw [map_comp_eq]
    exact map_tagged_forget P _ Q h
  let a : (Fin 2 × (Z × U)) ≃ ((Fin 2 × Z) × U) := (Equiv.prodAssoc _ _ _).symm
  have h2 : shannonEntropy (T.map F) =
      shannonEntropy (tagged (fun j => (P j).map f)) := by
    rw [← shannonEntropy_map_equiv a (tagged (fun j => (P j).map f)),
      ← map_tagged P f]
    dsimp only [T]
    rw [map_comp_eq, map_comp_eq]
    rfl
  have hq (j) : (P j).map g = Q.map Prod.snd := by
    rw [← h j, map_comp_eq]
    rfl
  have h3 : T.map G = Q.map Prod.snd := by
    dsimp only [T]
    rw [map_comp_eq]
    exact map_tagged_forget P g _ hq
  have h4 : shannonEntropy T = shannonEntropy (tagged P) :=
    shannonEntropy_map_equiv e (tagged P)
  change shannonEntropy (T.map E) + shannonEntropy (T.map F) - shannonEntropy T -
    shannonEntropy (T.map G) = _
  rw [h1, h2, h3, h4, entropy_tagged, entropy_tagged]
  unfold condMutualInfo
  dsimp only
  rw [h 0, h 1, hq 0, hq 1]
  ring

/-- No difference against the worse of the two fixed branches can be
positive in a single use of the tagged mixture. -/
theorem tagged_single_letter_le_zero
    (P : Fin 2 → ProbDist (V × Z × U)) (Q : ProbDist (V × U))
    (h : ∀ j, (P j).map (fun t => (t.1, t.2.2)) = Q) :
    condMutualInfo ((tagged P).map (fun p => (p.2.1, (p.1, p.2.2.1), p.2.2.2))) -
      max (condMutualInfo (P 0)) (condMutualInfo (P 1)) ≤ 0 := by
  rw [condMutualInfo_tagged P Q h]
  linarith [le_max_left (condMutualInfo (P 0)) (condMutualInfo (P 1)),
    le_max_right (condMutualInfo (P 0)) (condMutualInfo (P 1))]

#print axioms tagged_single_letter_le_zero

end InfoTheory.CompoundWiretapAttempt
