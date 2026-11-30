---
problem: zero-error-source-coding-side-info
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The catalog's Lean certificate now proves the Shannon-capacity lower bound for the
Witsenhausen rate and checks the exact pentagon benchmark. It gives an optimal coloring at
every even block length.

## Claims

1. **[proved]** For a nonempty finite graph $G$ with $N$ vertices, every proper coloring
   of $G^{\boxtimes k}$ with $m$ colors satisfies
   $N^k \le m\,\alpha(G^{\boxtimes k})$. Each color class is independent. Bounding
   $\alpha(G^{\boxtimes k})$ by $\Theta(G)^k$, then taking logarithms and the infimum
   over colorings, gives $R_0(G) \ge \log_2(N/\Theta(G))$.
2. **[proved]** The same lower bound holds with $\vartheta(G)$ in the denominator for
   every nonempty finite graph, from $\Theta(G) \le \vartheta(G)$.
3. **[proved]** For $C_5$ the map $(x,y)\mapsto x+2y\bmod 5$ properly colors the strong
   square in five colors. Indeed, if two block words are adjacent, both differences
   belong to $\{0,1,-1\}$ modulo 5 and at least one is nonzero. Their weighted sum is
   nonzero modulo 5. A code of length $2k$ applies the same coloring independently to
   $k$ pairs. Since the repository already proves $\Theta(C_5)=\sqrt5$, the first claim
   forces at least $5^k$ colors at every positive even block length. It also gives
   $R_0(C_5)=\log_2\sqrt5$, with the upper bound attained at block length two.

## Verification

The proofs live in `lean/InfoTheory/Known/Certificates/ZeroErrorSourceCodingSideInfo.lean`,
using the catalog definitions and `InfoTheory.Known.ZeroError`. Lean checks the square's
coloring by kernel reduction. The even-block theorem works for every natural $k$.
The lower bounds and the exact pentagon rate were checked on Lean 4.36.0 with the
repository's pinned Mathlib and use the standard Lean axioms. Computability of the
rate for an arbitrary finite graph remains open.

## References

- H. S. Witsenhausen, *The zero-error side information problem and chromatic numbers*,
  IEEE Transactions on Information Theory, 1976.
- L. Lovász, [On the Shannon capacity of a graph](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf),
  IEEE Transactions on Information Theory, 1979.
- N. Alon and A. Orlitsky, [Repeated Communication and Ramsey Graphs](https://web.math.princeton.edu/~nalon/PDFS/chann91.pdf),
  IEEE Transactions on Information Theory, 1995, pentagon example.

