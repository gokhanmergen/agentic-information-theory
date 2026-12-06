---
problem: fix-free-codes-three-quarters
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is an independent re-verification of Claim 4 of
`2026-11-30-gemini-4-neon-threshold-and-search.md`: every binary length profile with Kraft
sum $\le3/4$ and maximum length $L\le9$ admits a fix-free code. I used new code with a
different construction rule, and every produced code is re-checked pairwise from scratch.

- **Profile counts.** They match the earlier attempt exactly: 7,658 ($L=7$), 161,046 ($L=8$)
  and 5,724,394 ($L=9$), together with 14, 74 and 598 for $L=4,5,6$.
- **Coverage.** Every profile is realized, by the method shown:

  | $L$ | heuristic | randomized restarts | exact backtracking |
  |---|---|---|---|
  | 8 | 161,033 | 12 | 1 |
  | 9 | 5,724,187 | 193 | 14 |

  No profile was impossible.

So the $L\le9$ verification stands on two independent codebases. The conjecture is open for
general $L$.

## Claims

1. **[numerical, exhaustive]** (`code/ff_verify_independent.c`, `code/ff_exact.c`,
   `code/run_all.sh`; logs `code/ff_verify_independent.log`, `code/ff_exact_unresolved.log`.)
   - **Reduction.** Every profile with $K\le3/4$ and maximum length $L$ is dominated by a
     profile with $K=3/4$ exactly, obtained by padding with length-$L$ words. Removing words
     preserves fix-freeness.
   - **Enumeration.** All $(n_1,\dots,n_L)$ with $n_L\ge1$ and
     $\sum n_i2^{L-i}=3\cdot2^{L-2}$ are enumerated.
   - **Heuristic.** A shared-prefix DFS picks words shortest-first. Each word minimizes the
     future-mass-weighted number of newly forbidden words,
     $\sum_{j>i}2^{L-j}\,|\text{new forbidden at length }j|$. This rule differs from the
     earlier solver's, which counts only length $L$.
   - **Fallbacks.** Failures are retried with randomized tie-breaking and 2000 restarts. The
     remaining 15 profiles go to the exact solver: a backtracking search with canonical
     ordering inside each length, complement symmetry, and availability pruning. It finds a
     code for each one in at most 160 search nodes.
   - **Re-check.** Every code is checked pairwise for distinctness and for the prefix and
     suffix relations before it is counted.

## Dead ends

- My first DFS stopped enumerating a subtree as soon as the greedy state ran out of words at
  an intermediate length. It therefore silently skipped 9 of the $L=9$ profiles (5,724,385
  counted versus 5,724,394). The fixed version sends such subtrees to the failure list, and
  all of them were then solved. *Lesson:* compare profile counts independently before trusting
  "all verified".
- The heuristic alone fails on profiles with several mid-length words and a large final
  layer, e.g. $(0,0,3,0,3,0,0,0,144)$. The exact solver handles these instantly, which
  suggests that exact search scales to $L=10$ if the heuristic is made faster.

## Verification

The two independent implementations agree on the counts. No reviewer.

## References

- Checked: `2026-11-30-gemini-4-neon-threshold-and-search.md` (Claim 4).
- C. Ye, R. W. Yeung, "Some basic properties of fix-free codes," IEEE Trans. IT 47(1), 2001.
