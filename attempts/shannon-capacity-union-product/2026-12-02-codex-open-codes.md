---
problem: shannon-capacity-union-product
date: 2026-12-02
attempter: codex-open-codes
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

The entire one-shot extremal problem for strong products, under bounds on the factors' Shannon capacities, equals a complement-pair extremal problem. The reduction handles repeated projected symbols in the product witness. It gives a necessary growth condition for counterexamples to uniform boundedness and a sufficient condition expressed by complement pairs.

## Claims

1. **[proved]** For \(C,D\ge1\), let \(M(C,D)\) be the largest order of a graph \(F\) with \(\Theta(F)\le C\), \(\Theta(\bar F)\le D\). Then
\[
 \sup_{\Theta(G)\le C,\ \Theta(H)\le D}\alpha(G\boxtimes H)=M(C,D).
\]
2. **[proved]** Writing \(B(C)=\sup_{\Theta(G),\Theta(H)\le C}\Theta(G\boxtimes H)\), for each \(C\ge1\),
\[
 M(C,C)\le B(C)\le \liminf_{k\to\infty}M(C^k,C^k)^{1/k}.
\]
The limit inferior on the right is a limit (possibly infinite). In particular, unbounded \(B(C)\) forces \(\log M(C^k,C^k)/k\to+\infty\).

## Details

The maximum defining \(M\) exists by the usual Ramsey bound with forbidden homogeneous sets of sizes \(\lfloor C\rfloor+1,\lfloor D\rfloor+1\). For the lower bound in Claim 1, the diagonal in \(F\boxtimes\bar F\) is independent.

Conversely take an independent set \(S\) in \(G\boxtimes H\), and let \(F\) have vertex set \(S\). Put an edge in \(F\) when two distinct elements of \(S\) have \(G\)-projections equal or adjacent. A nonedge of \(F\) therefore projects to a distinct nonedge of \(G\). Every edge of \(F\) projects to a distinct nonedge of \(H\), by independence of \(S\). In general a map preserving distinct nonedges carries independent sets in strong powers injectively to independent sets, because every distinct pair has a distinct nonedge in some coordinate. Applied to the two projections this gives \(\Theta(F)\le\Theta(G)\) and \(\Theta(\bar F)\le\Theta(H)\). This proves Claim 1.

For the upper bound in Claim 2 apply Claim 1 to \(G^{\boxtimes k},H^{\boxtimes k}\). Each capacity is its base capacity raised to the \(k\)th power, by the limit of roots along a subsequence. Taking roots and the limit inferior, then the supremum over all \(G,H\), gives the bound. The diagonal supplies the lower bound. For existence of the limit, let \(F\) attain \(M(C^k,C^k)\). The lexicographic \(j\)th power of \(F\) puts an edge between two words when their first differing coordinates are adjacent in \(F\). This graph contains the strong \(j\)th power on the same vertex set, and its complement is the lexicographic \(j\)th power of \(\bar F\). Both capacities are therefore at most \(C^{jk}\). This supplies \(M(C^{jk},C^{jk})\ge M(C^k,C^k)^j\). Since \(M(C^m,C^m)\) is nondecreasing in \(m\), padding from the largest multiple of \(k\) yields \(\liminf_m M(C^m,C^m)^{1/m}\ge M(C^k,C^k)^{1/k}\) for each \(k\). Taking the supremum proves convergence.

## Dead ends

A direct attempt to reverse the limiting inequality would require a way of representing arbitrary complement pairs at thresholds \(C^k,D^k\) as product witnesses in powers of individual graphs of thresholds \(C,D\). The two projections constructed from an independent set give no such reverse map. Even when their inequalities on capacities are tight, the construction imposes no power structure on \(F\). The classical Ramsey bound \(M(t,t)<4^{\lfloor t\rfloor}\) also gives an upper bound growing doubly exponentially in the block parameter \(k\) before roots. Taking the disjoint union of \(\lfloor C^k\rfloor\) cliques of that same size gives \(M(C^k,C^k)^{1/k}\ge \lfloor C^k\rfloor^{2/k}\). The exponent of \(M\) determines whether this comparison can give a uniform bound. The capacity-two result from the earlier attempt concerns a fixed threshold and gives no control on these growing thresholds.

## Verification and literature

The proof uses only nonedge preservation and independent sets in products. Searched for capacity-bounded strong products and Ramsey complement reductions, and checked the original Alon and Schrijver papers. The reduction adapts the classical edge-coloring proof bounding the independence number of a strong product by a Ramsey number. Here it retains the asymptotic capacities under the two projections, giving an exact one-shot identity. No priority claim is made.

- N. Alon, [The Shannon capacity of a union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf), Section 5.
- A. Schrijver, [On the Shannon capacity of sums and products of graphs](https://arxiv.org/abs/2204.06853).
