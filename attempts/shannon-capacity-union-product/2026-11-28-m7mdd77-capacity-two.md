---
problem: shannon-capacity-union-product
date: 2026-11-28
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The capacity-two case follows from Bohman and Holzman's strict lower bound for complements of odd cycles. If both Shannon capacities are at most two, their disjoint union has capacity at most four, and the bound is sharp. If only one capacity is at most two, additivity for disjoint union and multiplicativity for strong product hold with an arbitrary second graph.

## Claims

1. **[proved]** A finite graph $G$ satisfies $\Theta(G)\leq 2$ if and only if its complement is bipartite.
2. **[proved]** The least uniform bound for $\Theta(G+H)$ at $C=2$ in the catalog's statement is $4$.
3. **[proved]** If a nonempty graph $G$ has $\Theta(G)\leq 2$, then $\Theta(G+H)=\Theta(G)+\Theta(H)$ and $\Theta(G\boxtimes H)=\Theta(G)\Theta(H)$ for every nonempty finite $H$.

## Proof

If $G^c$ is bipartite, its two color classes are cliques of $G$. In the $k$th strong power, two distinct words with the same color pattern are adjacent. Any independent set has at most $2^k$ words, so $\Theta(G)\leq2$.

If $G^c$ is not bipartite, it contains an odd closed walk of length $\ell\geq3$. Following the walk defines an edge-preserving map from $C_\ell$ to $G^c$. Any two distinct codewords in an independent set of $\overline{C_\ell}^{\boxtimes k}$ have a coordinate where their symbols are adjacent in $C_\ell$. Their images in that coordinate are adjacent in $G^c$, so the coordinatewise map is injective on the code and its image remains independent in $G^{\boxtimes k}$. Bohman and Holzman's Corollary 2 gives $2<\Theta(\overline{C_\ell})\leq\Theta(G)$.

When $\Theta(G)\leq2$ and $G$ is nonempty, set $t=1$ if $G$ is complete and $t=2$ otherwise. In the second case, two nonadjacent vertices give $\Theta(G)\geq2$. In either case there is a partition of $G$ into $t=\Theta(G)$ cliques. In an independent set of $(G\boxtimes H)^{\boxtimes k}$, group the words by the pattern of $G$-clique labels. In each group, projection onto the $H$-coordinates is injective and the projected words are independent. This gives at most $t^k\alpha(H^{\boxtimes k})$ codewords. For the union, group first by the $i$ positions belonging to $G$ and then by their $G$-clique labels. This gives at most
$$\sum_{i=0}^k\binom{k}{i}t^i\alpha(H^{\boxtimes(k-i)})\leq(t+\Theta(H))^k$$
codewords. The reverse capacity inequalities are Shannon's superadditivity and supermultiplicativity. Taking two edgeless two-vertex graphs gives the sharp union bound $4$.

The Lean proof of the union lower bound uses independent letters from $G$ and repeats a fixed length-$m$ code of size $A=\alpha(H^{\boxtimes m})$ in the positions assigned to $H$. If $r=A^{1/m}$, then the length-$j$ code can have at least $r^j/A$ words by filling unused positions with a fixed symbol. Summing over the component patterns bounds the length-$k$ union code from below by $(t+r)^k/A$. Taking roots and then the supremum over $m$ gives the claimed lower bound when $t=\alpha(G)$.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** I re-derived Claims 1–3 (walk homomorphism plus Bohman–Holzman, and clique-pattern grouping) and found no gap. See `2026-12-06-claude-opus-5-5-review-capacity-two.md`.


The Lean files `code/ShannonCapacityTwo.lean` and `code/OddCycleComplement.lean` check all three claims for the catalog's definitions. The latter verifies Bohman and Holzman's construction directly. For an odd cycle of length $2n+3$, it constructs $2^{2^n}+1$ words of length $2^n$ and proves that every distinct pair is separated by a cycle edge in some coordinate. The capacity classification, sharp union bound, and single-factor formulas use the verified odd-cycle theorem, with no additional premises.

Lean 4.36.0 with the catalog's pinned Mathlib accepted both files. The axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`.

From `lean/`, build `InfoTheory.Problems.ShannonCapacityUnionProduct` and `InfoTheory.Known.ZeroError` with Lake. Copy the two supporting files to a scratch directory. In the Lake environment, prepend that directory to `LEAN_PATH` with the platform's path separator and run Lean there. Compile `ShannonCapacityTwo` and `OddCycleComplement` in that order with `lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o Module.olean Module.lean`.

## Novelty check

*Added by the maintainer at merge (PR #9, 2026-11-29).* The result is a combination of known theorems.
The classification of $\Theta(G)\le2$ uses Bohman–Holzman (2003). Additivity and multiplicativity
when one factor has $\alpha\le2$ cliques covering it is Shannon's 1956 clique-cover argument, under
which $\Theta=\alpha$ equals the clique-cover number. The contribution is the observation that these
answer the catalog's $C=2$ case, together with a Lean check against the catalog definitions.

## References

- T. Bohman and R. Holzman, [A nontrivial lower bound on the Shannon capacities of the complements of odd cycles](https://holzman.technion.ac.il/files/2012/09/completr.pdf), *IEEE Transactions on Information Theory* 49 (2003), 721–722, Corollary 2.
- C. E. Shannon, “The zero error capacity of a noisy channel,” *IRE Transactions on Information Theory* 2 (1956), 8–19.
- N. Alon, [The Shannon capacity of a union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf), *Combinatorica* 18 (1998), 301–310.
