import InfoTheory.Core

namespace InfoTheory.Problems.UnionClosedSetsConjecture

/-- A finite family `F` of subsets of `Fin n` (represented as indicator vectors
    `Fin n → Bool`) is union-closed if the coordinatewise OR of any two members of `F`
    also belongs to `F`. -/
def IsUnionClosed {n : ℕ} (F : Finset (Fin n → Bool)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, (fun i => x i || y i) ∈ F

/-- The number of sets in `F` containing coordinate `i : Fin n`. -/
def coordCount {n : ℕ} (F : Finset (Fin n → Bool)) (i : Fin n) : ℕ :=
  (F.filter (fun x => x i = true)).card

/-- Frankl's Union-Closed Sets Conjecture (1979), highlighted via Gilmer's entropy method in
    Polyanskiy & Wu (2024, Intro p. xx, Part I p. 7, Exercise I.61 p. 189):
    Every union-closed family `F ⊆ {0, 1}^n` with `|F| ≥ 2` contains a coordinate `i`
    belonging to at least half of the sets in `F` (`|F| ≤ 2 * coordCount F i`).
    (Note that `2 ≤ F.card` automatically forces `1 ≤ n` and rules out `F = ∅` and
    `F = {∅}`.)
    It is known that `coordCount F i / |F| ≥ (3 - √5)/2 ≈ 0.38197` via the entropy method
    (Gilmer 2022; Alweiss–Huang–Sellke 2022; Chase–Lovett 2022; Sawin 2022; Pebody 2022;
    refined slightly above `0.3827` by Yu 2023, Cambie 2022, Liu 2023), while `1/2` is
    attained by `Finset.univ` for every `n ≥ 1`. -/
def Statement : Prop :=
  ∀ (n : ℕ) (F : Finset (Fin n → Bool)),
    IsUnionClosed F → 2 ≤ F.card →
    ∃ i : Fin n, F.card ≤ 2 * coordCount F i

def problem : OpenProblem where
  id := "union-closed-sets-conjecture"
  title := "Frankl's Union-Closed Sets Conjecture"
  category := .entropyInequalities
  status := .open
  posedBy := "Péter Frankl"
  posedYear := 1979
  statement := Statement

end InfoTheory.Problems.UnionClosedSetsConjecture
