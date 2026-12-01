import InfoTheory.Core

/-!
# Shortest Reset Input Sequence for Intersymbol-Interference Finite-State Channels
# (the Černý Conjecture)

Gallager (1968, §4.6 p. 111 and Problem 4.26) considers a finite-state channel whose memory is
pure intersymbol interference: the next state is a deterministic function `s' = f(s, x)` of the
current state `s` and the current input letter `x`.  Such a channel "can be driven into a known
state" if some finite input sequence `w` sends every initial state to the same final state.
Gallager's Problem 4.26 shows that if such a sequence exists, one of length at most `2^A - A`
exists, where `A` is the number of states.

The state-update map is exactly a deterministic finite automaton, a resetting input sequence is a
*synchronizing (reset) word*, and the sharp worst-case length is the subject of the Černý
conjecture (Černý 1964): the bound is `(A - 1)²`.  Černý's automata `C_A` show that `(A - 1)²`
cannot be lowered; the best proved upper bounds are cubic in `A` (Pin–Frankl 1983, Szykuła 2018,
Shitov 2019).

The input alphabet is `Fin k` (any finite alphabet is in bijection with one).
-/

namespace InfoTheory.Problems.CernyConjecture

/-- An input sequence `w` drives the deterministic state-update map `f : S → X → S` into a known
    state: the state reached after reading `w` does not depend on the initial state. -/
def IsResetSequence {S X : Type*} (f : S → X → S) (w : List X) : Prop :=
  ∀ s t : S, w.foldl f s = w.foldl f t

/-- **Černý conjecture, in Gallager's channel form.**  For every intersymbol-interference
    finite-state channel with `A` states and any finite input alphabet `Fin k`, if some input
    sequence drives the channel into a known state, then some such sequence has length at most
    `(A - 1)²`. -/
def Statement : Prop :=
  ∀ (A k : ℕ) (f : Fin A → Fin k → Fin A),
    (∃ w : List (Fin k), IsResetSequence f w) →
    ∃ w : List (Fin k), IsResetSequence f w ∧ w.length ≤ (A - 1) ^ 2

def problem : OpenProblem where
  id := "cerny-conjecture"
  title := "Shortest Reset Input Sequence for ISI Finite-State Channels (Černý Conjecture)"
  category := .channelCapacity
  status := .open
  posedBy := "Ján Černý; Robert G. Gallager"
  posedYear := 1964
  statement := Statement

end InfoTheory.Problems.CernyConjecture
