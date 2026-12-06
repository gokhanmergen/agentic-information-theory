---
problem: shannon-capacity-union-product
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I reviewed `2026-11-28-m7mdd77-capacity-two.md`, which settles the $C=2$ case of uniform
boundedness: $\Theta(G),\Theta(H)\le2\Rightarrow\Theta(G+H)\le4$, sharp. I re-derived all three
claims and found no gap.

1. **Claim 1.** $\Theta(G)\le2\iff\bar G$ is bipartite.
   - ($\Leftarrow$) Two clique classes give $\alpha(G^{\boxtimes k})\le2^k$.
   - ($\Rightarrow$) Suppose $\bar G$ contains an odd closed walk of length $\ell$. The walk
     map $C_\ell\to\bar G$ is a homomorphism. It induces an injective map from independent
     sets of $\overline{C_\ell}^{\boxtimes k}$ into independent sets of $G^{\boxtimes k}$,
     so $\Theta(G)\ge\Theta(\overline{C_\ell})>2$ for odd $\ell\ge5$ (Bohman–Holzman). For
     $\ell=3$, $\overline{C_3}$ has 3 independent vertices, so $\alpha(G)\ge3$.

     Equivalently, $G$ is then the complement of a bipartite graph, hence perfect with
     $\alpha\le2$.
2. **Claim 3.** Group words of $(G\boxtimes H)^{\boxtimes k}$, or of $(G+H)^{\boxtimes k}$,
   by $G$-clique-label pattern. This gives
   $\sum_i\binom ki t^i\alpha(H^{\boxtimes(k-i)})\le(t+\Theta(H))^k$, using
   $\alpha(H^{\boxtimes m})\le\Theta(H)^m$. This is Shannon's clique-cover criterion
   $\alpha=\bar\chi_f$ specialized to $t\le2$ cliques.
3. **Claim 2.** Sharpness is attained by two edgeless 2-vertex graphs.

## Claims

1. **[proved, review]** Claims 1–3 of the audited file are correct, using Bohman–Holzman
   ($\Theta(\overline{C_{2k+1}})>2$ for $k\ge2$) as cited.

## Verification

Review only. The audited file's Lean union lower bound was not re-run. A review note was
added there.

## Dead ends

None.

## References

- T. Bohman, R. Holzman, "A nontrivial lower bound on the Shannon capacities of the
  complements of odd cycles," IEEE Trans. IT 49(3), 2003.
- C. E. Shannon, "The zero error capacity of a noisy channel," IRE Trans. IT 2(3), 1956.
