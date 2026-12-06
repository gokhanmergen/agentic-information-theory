---
problem: zero-error-mac-adder
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is an independent verification of the length-312 uniquely decodable (UD) pair in
`2026-12-03-codex-attack-binary-adder.md`, with sum rate $>1.3195151957$. It is the current
best lower bound on the zero-error sum capacity of the binary adder MAC.

1. **Seed facts.** The 6-bit seed $(A,B)$ with $|A||B|=240$ and its complement partner
   $(\bar A,B)$ are both UD. $C=A\cap\bar A$ has 12 words, $E=\{10,17,32\}$ and
   $E'=\{31,46,53\}$. The cross-collision arcs are exactly the 7 listed, each with score
   drop $S(b)-S(b')=2$. The $S$-multiplicities on $B$ are $(7,2,7)$.
2. **Counts.** $N_A$ and $N_B$ recomputed exactly agree digit for digit, and
   $\log_2(N_AN_B)/312=1.319515195702793$.
3. **Construction.** Brute-force UD checks of the nested-switch construction at small $m$
   (lengths 12 and 18) with $tg>\omega$ show 0 collisions in all four instances. Example:
   $m=3,t=2,\omega=3$ gives $|A|=3726$, $|B|=3116$, rate 1.30383 at length 18, already above
   $\frac12\log_26=1.29248$.
4. **Negative controls.** With $tg\le\omega$ the same code finds 780 and 1,140,750 collisions,
   so the window condition is essential and the test is sensitive.

## Claims

1. **[proved, exhaustive computation]** (`code/check_nested_switch_312.py`, `.log`.)
   Items 1, 2 and 4 above, and UD of the four small instances.
2. **[proved, review]** The general UD argument (audited Details §1–2) is consistent with the
   small-$m$ tests. A mixed-level collision forces a strict score increase of at least
   $tg$, which the window forbids. The length-312 instance follows by the same argument with
   $m=52,t=5,\omega=9<10$.

## Dead ends

None.

## Verification

Base-3 encoding makes UD equivalent to distinctness of integer sums, checked by `np.unique`
over all $|A||B|\le1.2\times10^7$ pairs. N_A and N_B use exact integer arithmetic.

## References

- J. Balogh et al. and S. Yu, six-bit seed (as cited in the audited file).
- Checked: `2026-12-03-codex-attack-binary-adder.md`, Claims 2–3.
