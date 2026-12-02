import InfoTheory.Known.ZeroError

/-!
# Theorem 3(a): the cubic-residue graph `F = Cay(ℤ₁₃, H₁ ∪ H₂)`

* `cubicResidues = H₀ = {1, 5, 8, 12}` (checked to be `{x³ : x ∈ ℤ₁₃^*}`), its cosets
  `H₁ = 2H₀`, `H₂ = 4H₀`, and `cubicF := Cay(ℤ₁₃, H₁ ∪ H₂)`.
* `indepNumber_cubicF : α(F) = 2`.
* `indepNumber_strongPower_two_le_five_of_le_two`: for **every** finite graph with `α(G) ≤ 2`,
  `α(G ⊠ G) ≤ 5` (Ramsey, `R(3,3) = 6`). This replaces the paper's computer clique search.
* `indepNumber_cubicF_sq : α(F^{⊠2}) = 5` and `thirteen_le_indepNumber_cubicF_cube :
  13 ≤ α(F^{⊠3})` (the additive subgroup `{(c, 2c, 4c)}`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Known

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

/-! ## Ramsey bound `α(G) ≤ 2 → α(G ⊠ G) ≤ 5` -/

section Ramsey

variable {V : Type*} [Fintype V]

/-- Coordinate `i` separates `x` and `y`: distinct and non-adjacent in `G`. -/
private def Sep (G : SimpleGraph V) (i : Fin 2) (x y : Fin 2 → V) : Prop :=
  x i ≠ y i ∧ ¬ G.Adj (x i) (y i)

omit [Fintype V] in
/-- Distinct elements of an independent set of `G ⊠ G` are separated in some coordinate. -/
private lemma sep_of_indep {G : SimpleGraph V} {S : Finset (Fin 2 → V)}
    (hS : IsIndepSet (strongPower G 2) S) {x y : Fin 2 → V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) : Sep G 0 x y ∨ Sep G 1 x y := by
  by_contra hcon
  rw [not_or] at hcon
  refine hS x hx y hy ⟨hxy, fun i => ?_⟩
  have key : ∀ j : Fin 2, ¬ Sep G j x y → x j = y j ∨ G.Adj (x j) (y j) := by
    intro j hj
    by_cases hj' : x j = y j
    · exact Or.inl hj'
    · by_contra hcon'
      exact hj ⟨hj', fun h => hcon' (Or.inr h)⟩
  fin_cases i
  · exact key 0 hcon.1
  · exact key 1 hcon.2

/-- No three elements pairwise separated in the same coordinate when `α(G) ≤ 2`. -/
private lemma no_sep_triangle {G : SimpleGraph V} (hG : indepNumber G ≤ 2) (i : Fin 2)
    {a b c : Fin 2 → V} (hab : Sep G i a b) (hac : Sep G i a c) (hbc : Sep G i b c) : False := by
  classical
  have hind : IsIndepSet G {a i, b i, c i} := by
    intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (G.ne_of_adj huv) rfl
    · exact hab.2 huv
    · exact hac.2 huv
    · exact hab.2 (G.adj_comm _ _ |>.mp huv)
    · exact (G.ne_of_adj huv) rfl
    · exact hbc.2 huv
    · exact hac.2 (G.adj_comm _ _ |>.mp huv)
    · exact hbc.2 (G.adj_comm _ _ |>.mp huv)
    · exact (G.ne_of_adj huv) rfl
  have hcard : ({a i, b i, c i} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨a i, b i, c i, hab.1, hac.1, hbc.1, rfl⟩
  have := card_le_indepNumber hind
  omega

/-- **Ramsey bound** (`α(G ⊠ H) < R(α(G)+1, α(H)+1)` with `R(3,3) = 6`): every graph with
`α(G) ≤ 2` has `α(G^{⊠2}) ≤ 5`. Used for Theorem 3(a) in place of the paper's clique search. -/
theorem indepNumber_strongPower_two_le_five_of_le_two (G : SimpleGraph V)
    (h : indepNumber G ≤ 2) : indepNumber (strongPower G 2) ≤ 5 := by
  classical
  refine indepNumber_le_iff.2 fun S hS => ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  set T := S.erase v with hT
  have hTcard : 5 ≤ T.card := by
    rw [Finset.card_erase_of_mem hv]; omega
  have hTS : ∀ w ∈ T, w ∈ S ∧ w ≠ v := fun w hw =>
    ⟨Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun w => Sep G 0 v w)
  -- Generic triangle closing: three elements all separated from `v` in coordinate `i`.
  have close : ∀ i : Fin 2, ∀ A : Finset (Fin 2 → V), (∀ w ∈ A, w ∈ S ∧ w ≠ v ∧ Sep G i v w) →
      3 ≤ A.card → False := by
    intro i A hA hA3
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 (by omega : 2 < A.card)
    obtain ⟨haS, -, hva⟩ := hA a ha
    obtain ⟨hbS, -, hvb⟩ := hA b hb
    obtain ⟨hcS, -, hvc⟩ := hA c hc
    -- the other coordinate
    set j : Fin 2 := if i = 0 then 1 else 0 with hj
    have hij : ∀ x y, x ∈ S → y ∈ S → x ≠ y → ¬ Sep G i x y → Sep G j x y := by
      intro x y hx hy hxy hn
      rcases sep_of_indep hS hx hy hxy with h0 | h1
      · fin_cases i
        · exact absurd h0 hn
        · simpa [hj] using h0
      · fin_cases i
        · simpa [hj] using h1
        · exact absurd h1 hn
    by_cases h1 : Sep G i a b
    · exact no_sep_triangle h i hva hvb h1
    by_cases h2 : Sep G i a c
    · exact no_sep_triangle h i hva hvc h2
    by_cases h3 : Sep G i b c
    · exact no_sep_triangle h i hvb hvc h3
    exact no_sep_triangle h j (hij a b haS hbS hab h1) (hij a c haS hcS hac h2)
      (hij b c hbS hcS hbc h3)
  rcases le_or_gt 3 (T.filter fun w => Sep G 0 v w).card with hA | hA
  · refine close 0 _ (fun w hw => ?_) hA
    rw [Finset.mem_filter] at hw
    exact ⟨(hTS w hw.1).1, (hTS w hw.1).2, hw.2⟩
  · refine close 1 (T.filter fun w => ¬ Sep G 0 v w) (fun w hw => ?_) (by omega)
    rw [Finset.mem_filter] at hw
    obtain ⟨hwS, hwv⟩ := hTS w hw.1
    refine ⟨hwS, hwv, ?_⟩
    rcases sep_of_indep hS hv hwS (Ne.symm hwv) with h0 | h1
    · exact absurd h0 hw.2
    · exact h1

end Ramsey

/-! ## The cubic-residue graph -/

/-- `H₀ = {1, 5, 8, 12}`, the cubic residues modulo `13`. -/
def cubicResidues : Finset (ZMod 13) := {1, 5, 8, 12}

/-- `H₀` is the set of nonzero cubes in `ℤ₁₃`. -/
theorem cubicResidues_eq : cubicResidues = (Finset.univ.filter (· ≠ 0)).image (fun x : ZMod 13 => x ^ 3) := by
  decide

/-- The difference set `H₁ ∪ H₂ = 2H₀ ∪ 4H₀`. -/
def cubicFDiffs : Finset (ZMod 13) := cubicResidues.image (2 * ·) ∪ cubicResidues.image (4 * ·)

theorem cubicFDiffs_eq : cubicFDiffs = {2, 3, 4, 6, 7, 9, 10, 11} := by decide

/-- **Theorem 3** graph `F = Cay(ℤ₁₃, H₁ ∪ H₂)`: `x ~ y` iff `x - y ∈ H₁ ∪ H₂`. -/
def cubicF : SimpleGraph (ZMod 13) where
  Adj x y := x - y ∈ cubicFDiffs
  symm := ⟨fun x y h => by
    have key : ∀ d : ZMod 13, d ∈ cubicFDiffs → -d ∈ cubicFDiffs := by decide
    simpa using key _ h⟩
  loopless := ⟨fun x h => by
    simp only [sub_self] at h
    exact absurd h (by decide)⟩

instance cubicF_decAdj : DecidableRel cubicF.Adj := fun x y =>
  inferInstanceAs (Decidable (x - y ∈ cubicFDiffs))

/-- Non-edges of `F` (between distinct vertices) are exactly the differences in `H₀`. -/
theorem cubicF_adj_iff (x y : ZMod 13) : cubicF.Adj x y ↔ x ≠ y ∧ x - y ∉ cubicResidues := by
  have key : ∀ d : ZMod 13, d ∈ cubicFDiffs ↔ d ≠ 0 ∧ d ∉ cubicResidues := by decide
  change x - y ∈ cubicFDiffs ↔ _
  rw [key, sub_ne_zero]

/-- **Theorem 3(a)**, first claim: `α(F) = 2`. -/
theorem indepNumber_cubicF : indepNumber cubicF = 2 := by
  classical
  refine le_antisymm (indepNumber_le_iff.2 fun S hS => ?_)
    (le_indepNumber_iff.2 ⟨{0, 1}, by decide, by decide⟩)
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hlt
  have key : ∀ a b c : ZMod 13, a ≠ b → a ≠ c → b ≠ c →
      cubicF.Adj a b ∨ cubicF.Adj a c ∨ cubicF.Adj b c := by decide
  rcases key a b c hab hac hbc with h | h | h
  · exact hS a ha b hb h
  · exact hS a ha c hc h
  · exact hS b hb c hc h

/-- A 5-element independent set of `F^{⊠2}`. -/
theorem isIndepSet_cubicF_sq :
    IsIndepSet (strongPower cubicF 2) {![0, 0], ![1, 2], ![2, 5], ![3, 1], ![8, 10]} := by
  decide

/-- **Theorem 3(a)**, second claim: `α(F^{⊠2}) = 5`. The upper bound is the Ramsey bound
`indepNumber_strongPower_two_le_five_of_le_two`, not a computer search. -/
theorem indepNumber_cubicF_sq : indepNumber (strongPower cubicF 2) = 5 :=
  le_antisymm (indepNumber_strongPower_two_le_five_of_le_two cubicF indepNumber_cubicF.le)
    (le_indepNumber_iff.2 ⟨_, isIndepSet_cubicF_sq, by decide⟩)

/-- The additive subgroup `L = {(c, 2c, 4c) : c ∈ ℤ₁₃}` of the paper. -/
def cubicCode : Finset (Fin 3 → ZMod 13) := Finset.univ.image fun c : ZMod 13 => ![c, 2 * c, 4 * c]

theorem cubicCode_card : cubicCode.card = 13 := by decide

theorem isIndepSet_cubicCode : IsIndepSet (strongPower cubicF 3) cubicCode := by decide

/-- **Theorem 3(a)**, third claim: `α(F^{⊠3}) ≥ 13`. -/
theorem thirteen_le_indepNumber_cubicF_cube : 13 ≤ indepNumber (strongPower cubicF 3) :=
  le_indepNumber_iff.2 ⟨cubicCode, isIndepSet_cubicCode, cubicCode_card.ge⟩

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
