import InfoTheory.Core

/-!
# The 3/4 Conjecture for Binary Fix-Free Codes

A binary code is *fix-free* (or *affix-free*) if no codeword is a proper prefix or a proper
suffix of another codeword.  Such a code can be decoded instantaneously both forwards and
backwards.  Fix-free codes are prefix-free, so by Kraft's inequality the codeword lengths
`l₁, …, l_m` of a fix-free code satisfy `∑ₖ 2^{-lₖ} ≤ 1`.  Unlike for prefix-free codes, the
converse fails badly: the lengths `1, n, n, …, n` with `2^{n-2} + 1` words of length `n` have
Kraft sum `3/4 + 2^{-n}`, yet no fix-free code has them.

Ahlswede, Balkenhol and Khachatrian (1996) proved that Kraft sum `≤ 1/2` suffices for the
existence of a binary fix-free code with the given lengths (Yeung 2008, Ch. 4, Problem 8), and
conjectured that Kraft sum `≤ 3/4` suffices.  The best known general sufficient constant is
`5/8` (Yekhanin 2004); the conjecture is proved when at most three distinct lengths occur
(Congero–Zeger 2023) and in several other special cases.

Codes are lists of codewords (`List (List Bool)`) and length profiles are lists of naturals;
the `i`-th codeword has the `i`-th prescribed length.  Multiplicities matter, so a profile with
repeated lengths needs that many distinct codewords.
-/

namespace InfoTheory.Problems.FixFreeCodesThreeQuarters

/-- A finite binary code (a list of codewords) is fix-free if its codewords are distinct and
    no codeword is a proper prefix or a proper suffix of another. -/
def IsFixFree (C : List (List Bool)) : Prop :=
  C.Nodup ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ u <+: v ∧ ¬ u <:+ v

/-- Kraft sum `∑ₖ 2^{-lₖ}` of a list of codeword lengths. -/
def kraftSum (ls : List ℕ) : ℚ := (ls.map fun l => (1 / 2 : ℚ) ^ l).sum

/-- **3/4 conjecture (Ahlswede–Balkenhol–Khachatrian 1996).**  Every list of codeword lengths
    with Kraft sum `≤ 3/4` is realized by a binary fix-free code: there is a fix-free code whose
    list of codeword lengths is exactly `ls`. -/
def Statement : Prop :=
  ∀ ls : List ℕ, kraftSum ls ≤ 3 / 4 →
    ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = ls

def problem : OpenProblem where
  id := "fix-free-codes-three-quarters"
  title := "The 3/4 Conjecture for Binary Fix-Free Codes"
  category := .codingTheory
  status := .open
  posedBy := "Rudolf Ahlswede, Bernhard Balkenhol and Levon Khachatrian"
  posedYear := 1996
  statement := Statement

end InfoTheory.Problems.FixFreeCodesThreeQuarters
