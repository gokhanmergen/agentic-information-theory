import InfoTheory.Problems.UnionClosedSetsConjecture

/-!
# Certificate for `InfoTheory.Problems.UnionClosedSetsConjecture`

Frankl's union-closed sets conjecture (1979) asks whether every union-closed family
`F ⊆ {0, 1}^n` with `|F| ≥ 2` contains a coordinate `i` appearing in at least half of
the sets in `F` (`|F| ≤ 2 * coordCount F i`).

## Certified
* `coordCount_le_card`: `coordCount F i ≤ F.card` for every family `F` and coordinate `i`.
* `univ_isUnionClosed`, `univ_card_ge_two`, `univ_exact_half`: the full power set
  `Finset.univ` is union-closed with `2 ≤ F.card` for `n ≥ 1` and achieves
  `2 * coordCount Finset.univ i = F.card` for every `i`, certifying tightness of `1/2`.
* `singleton_mem_implies_half`: if `F` is union-closed and contains the singleton vector
  `e_i`, then `F.card ≤ 2 * coordCount F i`.
* `statement_n_zero`, `statement_n_one`, `statement_n_two`: the conjecture holds for all
  `n ≤ 2` (`n = 0` vacuously since `F.card ≤ 1`; `n = 1, 2` unconditionally).

## Not certified
* Gilmer's (2022) entropy bound (`≥ 0.01`) and its sharpenings to `(3 - √5) / 2`
  (Alweiss–Huang–Sellke 2022; Chase–Lovett 2022; Sawin 2022; Pebody 2022) and `> 0.3827`
  (Yu 2023; Cambie 2022; Liu 2023), as well as finite verifications for `n ≤ 12`.
-/

namespace InfoTheory.Known.Certificates.UnionClosedSetsConjecture

open InfoTheory.Problems.UnionClosedSetsConjecture

/-- Every coordinate count is bounded above by the family size. -/
theorem coordCount_le_card {n : ℕ} (F : Finset (Fin n → Bool)) (i : Fin n) :
    coordCount F i ≤ F.card :=
  Finset.card_filter_le F _

/-- The full power set `{0, 1}^n` is union-closed. -/
theorem univ_isUnionClosed (n : ℕ) :
    IsUnionClosed (Finset.univ : Finset (Fin n → Bool)) :=
  fun _ _ _ _ => Finset.mem_univ _

/-- For `n ≥ 1`, the full power set `{0, 1}^n` has at least two elements. -/
theorem univ_card_ge_two {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ (Finset.univ : Finset (Fin n → Bool)).card := by
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.le_self_pow (by omega) 2

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := fun x _ => by
    by_cases hx : p x <;> simp [hx]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

/-- **Tightness of `1/2`**: in the full power set `{0, 1}^n`, every coordinate `i : Fin n`
    appears in exactly half of the sets (`2 * coordCount Finset.univ i = |Finset.univ|`). -/
theorem univ_exact_half {n : ℕ} (i : Fin n) :
    2 * coordCount (Finset.univ : Finset (Fin n → Bool)) i =
      (Finset.univ : Finset (Fin n → Bool)).card := by
  let T := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => x i = true)
  let F := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ¬ x i = true)
  have hsum : T.card + F.card = (Finset.univ : Finset (Fin n → Bool)).card :=
    card_filter_add_not Finset.univ (fun x : Fin n → Bool => x i = true)
  have heq : T.card = F.card := by
    refine Finset.card_bij (fun x _ => Function.update x i !(x i)) ?_ ?_ ?_
    · intro x hx
      simp only [T, F, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [Function.update_self, hx]
    · intro x _ y _ hxy
      funext j
      by_cases hj : j = i
      · subst hj
        have h := congrFun hxy j
        simp only [Function.update_self] at h
        cases hx : x j <;> cases hy : y j <;> simp_all
      · have h := congrFun hxy j
        simpa [Function.update_of_ne hj] using h
    · intro y hy
      refine ⟨Function.update y i !(y i), ?_, ?_⟩
      · simp only [T, F, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hyf : y i = false := Bool.eq_false_iff.mpr hy
        simp [Function.update_self, hyf]
      · funext j
        by_cases hj : j = i
        · subst hj; simp [Function.update_self]
        · simp [Function.update_of_ne hj]
  change 2 * T.card = (Finset.univ : Finset (Fin n → Bool)).card
  omega

/-- **Singleton lemma** (folklore): if a union-closed family `F` contains the singleton vector
    `e_i`, then `i` belongs to at least half of the sets of `F`. -/
theorem singleton_mem_implies_half {n : ℕ} (F : Finset (Fin n → Bool)) (i : Fin n)
    (huc : IsUnionClosed F) (hsing : (fun j => decide (j = i)) ∈ F) :
    F.card ≤ 2 * coordCount F i := by
  let T := F.filter (fun x => x i = true)
  let S := F.filter (fun x => ¬ x i = true)
  have hsum : T.card + S.card = F.card :=
    card_filter_add_not F (fun x => x i = true)
  let g : (Fin n → Bool) → (Fin n → Bool) := fun x j => x j || decide (j = i)
  have hle : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, S, T, Finset.mem_filter] at hx ⊢
      exact ⟨huc x hx.1 _ hsing, by simp [g]⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, S, Finset.mem_filter] at hx hy
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Bool.eq_false_iff.mpr hx.2, Bool.eq_false_iff.mpr hy.2]
      · have := congrFun hxy j
        simpa [g, hj] using this
  change F.card ≤ 2 * T.card
  omega

/-- The degenerate case `n = 0` holds vacuously (since `|F| ≤ 1 < 2`). -/
theorem statement_n_zero (F : Finset (Fin 0 → Bool)) (_huc : IsUnionClosed F) (hcard : 2 ≤ F.card) :
    ∃ i : Fin 0, F.card ≤ 2 * coordCount F i := by
  have hle : F.card ≤ 1 := by
    calc F.card ≤ Fintype.card (Fin 0 → Bool) := Finset.card_le_univ F
      _ = 1 := by simp
  omega

/-- Frankl's conjecture holds for all union-closed families on `n = 1` element. -/
theorem statement_n_one (F : Finset (Fin 1 → Bool)) (_huc : IsUnionClosed F) (hcard : 2 ≤ F.card) :
    ∃ i : Fin 1, F.card ≤ 2 * coordCount F i := by
  have hle : F.card ≤ Fintype.card (Fin 1 → Bool) := Finset.card_le_univ F
  have hFcard : F.card = Fintype.card (Fin 1 → Bool) := by
    have hc : Fintype.card (Fin 1 → Bool) = 2 := by simp
    omega
  have hF : F = Finset.univ := Finset.eq_univ_of_card F hFcard
  subst hF
  exact ⟨0, le_of_eq (univ_exact_half (n := 1) 0).symm⟩

/-- Frankl's conjecture holds for all union-closed families on `n = 2` elements. -/
theorem statement_n_two (F : Finset (Fin 2 → Bool)) (huc : IsUnionClosed F) (hcard : 2 ≤ F.card) :
    ∃ i : Fin 2, F.card ≤ 2 * coordCount F i := by
  by_cases h0 : (fun j : Fin 2 => decide (j = 0)) ∈ F
  · exact ⟨0, singleton_mem_implies_half F 0 huc h0⟩
  · by_cases h1 : (fun j : Fin 2 => decide (j = 1)) ∈ F
    · exact ⟨1, singleton_mem_implies_half F 1 huc h1⟩
    · let allFalse : Fin 2 → Bool := fun _ => false
      let allTrue : Fin 2 → Bool := fun _ => true
      have hsub : F ⊆ ({allFalse, allTrue} : Finset (Fin 2 → Bool)) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases hx0 : x 0 <;> cases hx1 : x 1
        · left; funext j; fin_cases j <;> simpa [allFalse]
        · exfalso; apply h1
          convert hx using 1
          funext j; fin_cases j <;> simpa
        · exfalso; apply h0
          convert hx using 1
          funext j; fin_cases j <;> simpa
        · right; funext j; fin_cases j <;> simpa [allTrue]
      have hne : allFalse ≠ allTrue := by
        intro h; have := congrFun h 0; simp [allFalse, allTrue] at this
      have hpair_card : ({allFalse, allTrue} : Finset (Fin 2 → Bool)).card = 2 :=
        Finset.card_pair hne
      have hFeq : F = {allFalse, allTrue} :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      refine ⟨0, ?_⟩
      rw [hFeq, hpair_card]
      have hfilt : ({allFalse, allTrue} : Finset (Fin 2 → Bool)).filter (fun x => x 0 = true) =
          {allTrue} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · simp [allFalse] at hx
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
      simp [coordCount, hfilt]

end InfoTheory.Known.Certificates.UnionClosedSetsConjecture
