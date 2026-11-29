---
problem: sperner-capacity-directed-graphs
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The Lean certificate now includes Alon's out-degree and in-degree upper bounds,
with an exact result for every consistently directed cycle.

## Claims

1. **[proved]** If every vertex of a finite digraph $D$ has out-degree at most $d$,
   every $D$-Sperner code of block length $k$ has at most $(d+1)^k$ words. Assign
   an injective rational label to each vertex. For a codeword $x$, use the product
   over coordinates of the univariate polynomial whose roots are the labels of the
   outgoing neighbors of $x_i$. Evaluation on the code gives a diagonal matrix with
   nonzero diagonal. Thus the coefficient vectors are linearly independent, and
   there are only $(d+1)^k$ monomials of degree at most $d$ in each coordinate.
2. **[proved]** Reversing every edge preserves the code condition because it
   already holds for both orders of each pair. Applying the finite-block bound
   to a graph and its reverse gives $2^{\Sigma(D)}\le 1+\min(d^+,d^-)$ for every
   nonempty finite digraph, where $d^+$ and $d^-$ are the maximum degrees.
3. **[proved]** For every $m\ge2$, a consistently directed cycle on $m$ vertices has
   $\Sigma=1$. The upper bound uses maximum out-degree one. The lower bound uses
   the existing balanced binary codes built from a single directed edge.

## Verification

The catalog module `InfoTheory.Known.Certificates.SpernerCapacityDirectedGraphs`
was checked on Lean 4.36.0 with pinned Mathlib. Its degree bounds and cycle identity
use only the standard Lean axioms. The general random-tournament conjecture remains open.

## References

- Noga Alon, [On the Capacity of Digraphs](https://web.math.princeton.edu/~nalon/PDFS/sperner1.pdf),
  European Journal of Combinatorics, 1998, Theorem 1.2 and Section 2.
- Aart Blokhuis, [On the Sperner Capacity of the Cyclic Triangle](https://emis.de/ft/43397),
  Journal of Algebraic Combinatorics, 1993.

