import InfoTheory.Problems.ListDecodingZeroErrorCapacity

/-!
# Explicit trifferent codes of small length

This file certifies explicit trifferent codes against the frozen predicate
`InfoTheory.Problems.ListDecodingZeroErrorCapacity.IsTrifferentCode`.

* `length_ten_thirty_one`: a trifferent code of length `10` with `31` words, so `T(10) ≥ 31`.
  The best previously recorded value was `T(10) ≥ 30`.

Words are given as natural numbers; coordinate `i` of the word `k` is the `i`-th ternary
digit of `k` (least significant digit first). The code is closed under negation
`x ↦ -x` (coordinatewise mod 3); it was found by a tabu search over unions of orbits of
that involution. The search is irrelevant for correctness: the kernel checks every
unordered triple of distinct words by `decide +kernel`.
-/

namespace InfoTheory.PaperProofs.TrifferentSmallLengthCodes

open InfoTheory.Problems.ListDecodingZeroErrorCapacity

/-- The `i`-th ternary digit of `k`. -/
def digit (k i : ℕ) : ℕ := (k / 3 ^ i) % 3

/-- The word of length `n` encoded by the natural number `k`. -/
def wordOfNat (n k : ℕ) (i : Fin n) : Fin 3 :=
  ⟨digit k i.val, Nat.mod_lt _ (by decide)⟩

/-- The code (as a finset of words) encoded by a list of natural numbers. -/
def codeOfList (n : ℕ) (words : List ℕ) : Finset (Fin n → Fin 3) :=
  (words.map (wordOfNat n)).toFinset

/-- Coordinate `i` separates `x, y, z`. -/
def separatesAt (x y z i : ℕ) : Bool :=
  decide (digit x i ≠ digit y i ∧ digit y i ≠ digit z i ∧ digit x i ≠ digit z i)

/-- Boolean trifference check over all ordered triples of list entries. -/
def checkCode (n : ℕ) (words : List ℕ) : Bool :=
  words.all fun x => words.all fun y => words.all fun z =>
    if x = y ∨ y = z ∨ x = z then true else (List.range n).any (separatesAt x y z)

/-- Soundness of the Boolean check. -/
theorem checkedCode_isTrifferent {n : ℕ} {words : List ℕ}
    (h : checkCode n words = true) : IsTrifferentCode n (codeOfList n words) := by
  intro x hx y hy z hz hxy hyz hxz
  simp only [codeOfList, List.mem_toFinset, List.mem_map] at hx hy hz
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨c, hc, rfl⟩ := hz
  have hab : a ≠ b := fun hab => hxy (congrArg (wordOfNat n) hab)
  have hbc : b ≠ c := fun hbc => hyz (congrArg (wordOfNat n) hbc)
  have hac : a ≠ c := fun hac => hxz (congrArg (wordOfNat n) hac)
  have hcheck := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h _ ha) _ hb) _ hc
  simp only [hab, hbc, hac, or_self, ite_false] at hcheck
  obtain ⟨i, hi, hsep⟩ := List.any_eq_true.mp hcheck
  refine ⟨⟨i, List.mem_range.mp hi⟩, ?_⟩
  simp only [separatesAt, decide_eq_true_eq] at hsep
  exact ⟨fun e => hsep.1 (congrArg Fin.val e), fun e => hsep.2.1 (congrArg Fin.val e),
    fun e => hsep.2.2 (congrArg Fin.val e)⟩

/-- The 31 words of the length-10 code. -/
def wordsTen : List ℕ :=
  [0, 2257, 4067, 4424, 5692, 7038, 10312, 12047, 13725, 17449, 18401, 21003, 21680,
    22233, 25650, 27413, 28920, 32735, 33605, 35229, 38926, 40405, 41241, 42471, 44466,
    47434, 49394, 50424, 54571, 55747, 57111]

/-- `T(10) ≥ 31`: an explicit trifferent code of length 10 with 31 codewords. -/
theorem length_ten_thirty_one :
    ∃ C : Finset (Fin 10 → Fin 3), IsTrifferentCode 10 C ∧ C.card = 31 :=
  ⟨codeOfList 10 wordsTen, checkedCode_isTrifferent (by decide +kernel), by decide +kernel⟩

end InfoTheory.PaperProofs.TrifferentSmallLengthCodes

run_cmd do
  let env ← Lean.getEnv
  let namespaceName : Lean.Name := `InfoTheory.PaperProofs.TrifferentSmallLengthCodes
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && info.isTheorem then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The small-length trifferent-code axiom guard found no public theorems."
  Lean.logInfo m!"Small-length trifferent-code axiom guard passed for {checked} public theorems."
