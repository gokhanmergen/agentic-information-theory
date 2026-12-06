---
problem: cerny-conjecture
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is an independent exhaustive check of Claim 1 of `2026-12-03-codex-attack-cerny.md`: the
Černý bound holds for automata whose letters are one permutation plus simple idempotents
$e_{p\to q}$. The audited file verified its Boolean-power formula against subset BFS. This
check is separate, enumerates every case for $n\le8$, and checks the bound itself rather than
the formula.

- **Coverage.** $n\le8$ states, every permutation up to conjugacy (one per cycle type), and
  every choice of one or two simple idempotents: 56,431 automata in all, 7,117 of them
  synchronizing.
- **Result.** The exact reset threshold, by BFS over subsets, never exceeds $(n-1)^2$.
- **One idempotent.** The maximum is exactly $(n-1)^2$ for every $n\le8$, attained $n$
  times. These are the Černý automata, an $n$-cycle with one merge in each relabelling
  orbit.
- **Two idempotents.** The maximum is strictly smaller:

  | $n$ | 3 | 4 | 5 | 6 | 7 | 8 |
  |---|---|---|---|---|---|---|
  | max reset threshold | 3 | 6 | 12 | 17 | 30 | 37 |

## Claims

1. **[proved, exhaustive computation]** (`code/perm_idempotent_check.py`, `.log`, 23 s.)
   For $2\le n\le8$, every synchronizing automaton with one permutation letter and one or
   two simple-idempotent letters has reset threshold $\le(n-1)^2$. Equality occurs only
   with one idempotent.
2. **[conjectural]** With $k\ge2$ simple idempotents and one permutation, the maximum reset
   threshold is $<(n-1)^2$ for $n\ge3$. The data show a gap growing with $n$
   ($49-37=12$ at $n=8$).

## Dead ends

None.

## Verification

Exhaustive and deterministic. Relabelling symmetry is used only through conjugacy of the
permutation, with all idempotent pairs then enumerated, so no case is lost.

## References

- Checked: `2026-12-03-codex-attack-cerny.md` (Claim 1).
- J. Černý, "Poznámka k homogénnym experimentom s konečnými automatmi," Mat.-Fyz. Čas.
  14, 1964.
