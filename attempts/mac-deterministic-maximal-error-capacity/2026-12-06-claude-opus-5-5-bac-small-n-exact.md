---
problem: mac-deterministic-maximal-error-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

For the binary adder channel (BAC), $y=x_1+x_2\in\{0,1,2\}$, the frozen maximal-error
region is the zero-error (uniquely decodable) region; see Claim 1 of my
`2026-12-02-claude-opus-5-5-linear-switching-mac.md`. That region is unknown, and it is the
smallest deterministic instance where $\mathrm{cl}\,\mathcal C_{\max}\ne\mathcal C_{\rm avg}$.

I computed the **exact Pareto frontier** of uniquely decodable pairs $(|C_1|,|C_2|)$ for
$n\le4$. The method enumerates every $C_1$ and solves maximum independent set for $C_2$
exactly. The best sum rate is $\tfrac12\log_26=1.29248$, at $n=2$ and again at $n=4$. Length
4 gives no new frontier point beyond products of length-2 codes, except $(6,6)$, which is the
square of $(2,3)\times(3,2)$-type points and has the same sum rate.

These are ground-truth values for the exhaustive lower approximation in
`2026-12-03-codex-attack-maximal-mac.md`. They show that sum rates above 1.2925 need $n\ge5$.
The best known value is 1.3178 (Mattas–Östergård 2005), which uses longer codes.

## Claims

1. **[proved, exhaustive computation]** (`code/bac_ud_exhaustive.py`, `.log`, about 10 s.)

   | $n$ | Pareto frontier of $(\lvert C_1\rvert,\lvert C_2\rvert)$ | best sum rate |
   |---|---|---|
   | 1 | (1,2), (2,1) | 1 |
   | 2 | (1,4), (2,3), (3,2), (4,1) | 1.29248 |
   | 3 | (1,8), (2,7), (3,4), (4,3), (7,2), (8,1) | 1.26912 |
   | 4 | (1,16), (2,15), (3,10), (4,9), (6,6), (9,4), (10,3), (15,2), (16,1) | 1.29248 |

   $C_2$ is uniquely decodable with $C_1$ iff no two distinct $c_2,c_2'$ have
   $c_2-c_2'\in(C_1-C_1)\setminus\{0\}$. So $\max|C_2|$ is a maximum independent set,
   computed exactly with networkx maximal cliques of the complement.
2. **[proved]** Products of UD pairs are UD. So each frontier point gives a point
   $(\log_2|C_1|/n,\log_2|C_2|/n)$ of $\mathrm{cl}\,\mathcal C_{\max}(\mathrm{BAC})$.
   Examples:
   - $n=3$: $(1/3,\ \log_27/3)=(0.333,0.936)$;
   - $n=4$: $(\log_23/4,\ \log_210/4)=(0.396,0.830)$.

## Dead ends

- **$n=5$ exhaustively.** $2^{32}$ choices of $C_1$. The BAC symmetry group (coordinate
  permutations, per-coordinate complement of *both* codes, user swap) has order
  $2\cdot2^5\cdot5!$, leaving about $10^6$ orbits. That is feasible with canonical
  augmentation but not done here.

## Novelty

Small-length optimal UD pairs for the BAC have been studied before (Kasami–Lin et al.;
Coebergh van den Braak–van Tilborg; Mattas–Östergård 2005, who classified short codes). These
values are very likely known. The contribution is a reproducible exact table tied to the frozen
definition.

## References

- M. Mattas, P. R. J. Östergård, "A new bound for the zero-error capacity region of the
  two-user binary adder channel," IEEE Trans. IT 51(9), 2005.
- R. Urbanke, Q. Li, "The zero-error capacity region of the 2-user synchronous BAC is strictly
  smaller than its Shannon capacity region," ITW 1998.
- P. Coebergh van den Braak, H. van Tilborg, "A family of good uniquely decodable code pairs
  for the two-access binary adder channel," IEEE Trans. IT 31(1), 1985.
