---
problem: sperner-capacity-directed-graphs
date: 2026-12-02
attempter: codex-open-codes
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Alon remarks that a random \(n\)-vertex tournament has Sperner capacity \(o(n)\) in alphabet-size units. Packing induced subtournaments with small fitting rank gives an explicit \(O(n/\sqrt{\log n})\) upper bound. The low-rank pieces come from rational fooling-set matrices.

## Claims

1. **[proved]** With probability tending to one, a uniform random tournament \(T_n\) admits a rational matrix \(M\) of rank \(O(n/\sqrt{\log n})\) whose diagonal is nonzero and whose entry \(M_{uv}\) vanishes for every arc \(u\to v\). In particular \(2^{\Sigma(T_n)}=O(n/\sqrt{\log n})\) with probability tending to one.

## Details

Write \(L=\lceil 100\ln n\rceil\). With probability tending to one, all ordered disjoint sets of size \(L\) have at least \(L^2/3\) arcs from the first to the second. For any fixed pair the arc count is \(\mathrm{Bin}(L^2,1/2)\), with failure probability at most \(\exp(-L^2/18)\) by Hoeffding. There are at most \(n^{2L}\) pairs. On this event, whenever \(|B|\ge L\), fewer than \(L\) vertices outside \(B\) send fewer than \(|B|/3\) arcs into \(B\). Otherwise choose \(L\) such vertices and average over \(L\)-subsets of \(B\) to contradict the event. The same property holds for incoming arcs by reversing the ordered sets.

Take \(m=\lfloor(\ln n)/4\rfloor\). Every vertex subset of order at least \(\lceil\sqrt n\rceil\) contains any prescribed tournament \(P\) of order \(m\). Start with disjoint candidate sets of size \(\lfloor \sqrt n/m\rfloor\) for the vertices of \(P\). Choose the vertices one at a time, and shrink each future candidate set to the neighborhood required by its arc to the chosen vertex. At most \((m-1)(L-1)\) options fail to have at least a third of each required neighborhood, since for each future set fewer than \(L\) choices are bad. There is still a good choice: throughout, every current set has size at least \(3^{-m}\lfloor\sqrt n/m\rfloor>mL\) for all sufficiently large \(n\). This embeds the whole prescribed tournament, uniformly over the choice of the initial large subset.

Friesen, Hamed, Lee and Theis give an \(r(r+1)/2\)-square rational fooling-set matrix of rank \(r\) for every \(r\ge1\), with nonzero diagonal and \(M_{uv}M_{vu}=0\) off-diagonal. Choose \(r=\lceil\sqrt{2m}\rceil\), restrict to \(m\) indices, and let \(P\) choose an arc in a zero direction for every pair. Its fitting rank is at most \(r\). Greedily remove induced copies of \(P\) until the remainder has fewer than \(\lceil\sqrt n\rceil\) vertices. The block diagonal matrix of their fitting matrices and the identity on the leftover vertices fits the tournament, including all cross-piece arcs. Its rank is at most \((n/m)r+\lceil\sqrt n\rceil=O(n/\sqrt{\ln n})\).

As in the earlier small-tournament and degree-bound attempts, the tensor power of this fitting matrix restricted to any Sperner code is diagonal with nonzero diagonal. Thus \(|S|\le\operatorname{rank}(M)^k\) at block length \(k\).

## Dead ends

The block-diagonal strategy faces a quantitative limitation for pieces of order \(O(\log n)\). Any fitting matrix over any field for a tournament of order \(m\) has \(M\circ M^{\mathsf T}\) invertibly diagonal, so \(m\le\operatorname{rank}(M)^2\) by restricting a tensor product. Consequently, partition-based tensor certificates with those piece sizes cannot have rank \(o(n/\sqrt{\log n})\). Further savings by a rank method would need interactions across the pieces or a stronger bound for larger induced pieces.

## Verification and literature

The proof uses the cited rational fooling-set construction and elementary concentration. Searches for random-tournament Sperner capacity and fooling-set rank located Alon's qualitative remark and the fooling-set construction. I did not locate this combination in those sources. The logarithmic-capacity conjecture remains open.

- N. Alon, [On the capacity of digraphs](https://web.math.princeton.edu/~nalon/PDFS/sperner1.pdf), European Journal of Combinatorics 19 (1998), Theorem 1.2 and Section 4.
- M. Friesen, A. Hamed, T. Lee and D. O. Theis, [Fooling sets and rank](https://arxiv.org/abs/1208.2920), European Journal of Combinatorics 48 (2015), Theorem 5.1.
