import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.DmcReliabilityLimitExistence

/-- Upper (limsup) reliability function `Ē(W, R)` of a DMC `W` at rate `R` (in bits):
    the supremum of all exponents `E` achieved along infinitely many blocklengths `n`. -/
noncomputable def upperReliabilityFunction {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (W : DMC α β) (R : ℝ) : ℝ :=
  sSup { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
    dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }

/-- Existence of the Reliability Function Limit for Discrete Memoryless Channels
    (Shannon–Gallager–Berlekamp 1967; Csiszár–Körner 1981, Ch. 2 §5, Problem 6(b), p. 181):
    for every strictly positive DMC `W` (`W(y|x) > 0`, ensuring finite error exponents) and
    every rate `0 < R < C(W)`, the lower (liminf) reliability function `reliabilityFunction W R`
    equals the upper (limsup) reliability function `upperReliabilityFunction W R`, i.e., the
    limit `lim_{n → ∞} -(1/n) log₂ P_e*(W, n, ⌈2^{nR}⌉)` exists.
    Known for `R ≥ R_crit` (where both equal `E_r(R) = E_sp(R)`), open for `0 < R < R_crit`. -/
def Statement : Prop :=
  ∀ (kX kY : ℕ), 2 ≤ kX → 1 ≤ kY →
    ∀ (W : DMC (Fin kX) (Fin kY)) (R : ℝ),
      W.IsPositive → 0 < R → R < W.capacity →
      reliabilityFunction W R = upperReliabilityFunction W R

def problem : OpenProblem where
  id := "dmc-reliability-limit-existence"
  title := "Existence of the Reliability Function Limit for Discrete Memoryless Channels"
  category := .channelCapacity
  status := .open
  posedBy := "Claude E. Shannon, Robert G. Gallager, and Elwyn R. Berlekamp; Imre Csiszár and János Körner"
  posedYear := 1967
  statement := Statement

end InfoTheory.Problems.DmcReliabilityLimitExistence
