import InfoTheory.Core

/-!
# Zero-Error List-of-3 Capacity of the 4/3 Channel (Perfect 4-Hashing)

A code `C ⊆ {0,1,2,3}^n` is a *4-hash code* (a perfect 4-hash family of size `|C|` with `n`
functions into a 4-set) if every four distinct codewords have a coordinate at which they take
four distinct values.  Equivalently, `C` is a zero-error code under list decoding with list size
`3` for Elias's `4/3` channel, whose output on input `x ∈ {0,1,2,3}` can be any symbol other
than `x`: no output sequence is compatible with four distinct codewords.

Let `M(n)` be the largest size of a 4-hash code of length `n`; the rate is
`R₄ = limsup_{n → ∞} (1/n) log₂ M(n)` (bits per channel use).  Determining `R₄` is open; this
is the `b = k = 4` case of the perfect-hashing problem of Fredman–Komlós (1984) and Körner
(*The information theory of perfect hashing*, Cover–Gopinath 1987, §3.2).  The case `b = k = 3`
(trifferent codes) is the separate entry `ListDecodingZeroErrorCapacity`.

Known bounds: `0.0495860 ≤ R₄` (Xing–Yuan, Combinatorica 2023, beating the random-coding rate
`(1/3) log₂(32/29) ≈ 0.04734`), and `R₄ ≤ 6/19 ≈ 0.31579` (Dalai–Guruswami–Radhakrishnan,
IEEE Trans. Inf. Theory 2020), improving `log₂(4/3)` (counting), `3/8` (Fredman–Komlós 1984)
and `0.3512` (Arikan 1994).  The formal statement asks whether the 6/19 bound can be beaten.

Note: 4-hash codes are not closed under concatenation (`M(1) = M(2) = 4`), so the rate is a
`limsup`, written as the `sInf` of eventual upper bounds on `log₂|C|/n`.
-/

namespace InfoTheory.Problems.PerfectHashingFourCapacity

/-- A 4-hash code (perfect 4-hash family) of length `n`: for every four pairwise distinct
    codewords `x, y, z, w ∈ C ⊆ (Fin 4)^n` there is a coordinate `i` at which the four symbols
    `x i, y i, z i, w i` are pairwise distinct.  Equivalently, a zero-error list-of-3 code for
    Elias's `4/3` channel. -/
def IsFourHashCode (n : ℕ) (C : Finset (Fin n → Fin 4)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ w ∈ C,
    x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    ∃ i : Fin n, x i ≠ y i ∧ x i ≠ z i ∧ x i ≠ w i ∧ y i ≠ z i ∧ y i ≠ w i ∧ z i ≠ w i

/-- Zero-error list-of-3 capacity of the `4/3` channel, `R₄ = limsup_{n → ∞} (1/n) log₂ M(n)`
    (bits), where `M(n)` is the largest size of a 4-hash code of length `n`.  Written as the
    infimum of all eventual upper bounds `r` on the rates `log₂|C|/n` of nonempty 4-hash codes. -/
noncomputable def fourHashRate : ℝ :=
  sInf { r : ℝ | ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    ∀ C : Finset (Fin n → Fin 4), C.Nonempty → IsFourHashCode n C →
      log2 (C.card : ℝ) / (n : ℝ) ≤ r }

/-- **Perfect 4-hashing / zero-error list-of-3 capacity of the `4/3` channel.**
    It is known that `0.0495860 ≤ R₄ ≤ 6/19 ≈ 0.31579` (Xing–Yuan 2023;
    Dalai–Guruswami–Radhakrishnan 2020).  Is `R₄` strictly smaller than the
    Dalai–Guruswami–Radhakrishnan upper bound `6/19`? -/
def Statement : Prop :=
  fourHashRate < (6 : ℝ) / 19

def problem : OpenProblem where
  id := "perfect-hashing-four-capacity"
  title := "Zero-Error List-of-3 Capacity of the 4/3 Channel (Perfect 4-Hashing)"
  category := .zeroError
  status := .open
  posedBy := "János Körner; Michael L. Fredman and János Komlós"
  posedYear := 1987
  statement := Statement

end InfoTheory.Problems.PerfectHashingFourCapacity
