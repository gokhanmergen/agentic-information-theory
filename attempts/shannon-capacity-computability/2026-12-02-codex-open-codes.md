---
problem: shannon-capacity-computability
date: 2026-12-02
attempter: codex-open-codes
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

Simultaneous strict upper bounds on the values of one spectral point reduce to strict upper bounds on Shannon capacities of explicitly constructed finite graphs. This identifies a finite-query version of the effective search problem for the asymptotic spectrum that is equivalent to computing Shannon capacity.

## Approach

Use disjoint union for addition and strong powers for high moments in Zuiddam's duality. The normalization is rational, so the construction uses only unweighted graphs.

## Claims

1. **[proved]** Let $G_1,\ldots,G_d$ be nonempty finite graphs and $r_1,\ldots,r_d$ positive rational numbers. Define
   $$
   a=\min_{\phi\in\Delta}\max_{1\le i\le d}\frac{\phi(G_i)}{r_i},
   $$
   where $\Delta$ is the asymptotic spectrum of finite graphs. Choose an integer $B>0$ for which each $B/r_i$ is integral. An effective construction gives a graph $H_j$ for every integer $j\ge1$ such that
   $$
   a\ \le\ \frac{\Theta(H_j)^{1/j}}B\ \le\ d^{1/j}a.
   $$
   Thus the minimax value $a$ is uniformly computable with a Shannon capacity oracle, using a single graph per required accuracy.
2. **[proved]** The following semidecision problem is equivalent to computability of $\Theta$ on finite graphs. Given $(G_i,r_i)_{i=1}^d$, halt exactly when some $\phi\in\Delta$ satisfies $\phi(G_i)<r_i$ simultaneously for all $i$.

## Details

**1. Encoding a finite family in one graph.** Take $H_j$ to be the disjoint union of $(B/r_i)^j$ copies of $G_i^{\boxtimes j}$ for each $i$. By additivity, multiplicativity and duality,
$$
\frac{\Theta(H_j)^{1/j}}B
 =\min_{\phi\in\Delta}
   \left(\sum_{i=1}^d\left(\frac{\phi(G_i)}{r_i}\right)^j\right)^{1/j}.
$$
The $\ell^j$ norm lies between the maximum and $d^{1/j}$ times the maximum. This proves the displayed bounds. The minima exist by compactness of the spectrum. More explicitly, each coordinate lies in $[1,|V(G)|]$ for a nonempty graph, and the normalization, additivity, multiplicativity and cohomomorphism inequalities define closed subsets of their product.

An a priori bound on $a$ is $U=\max_i |V(G_i)|/r_i$. To approximate $a$ within $\eta>0$, take $j$ with $(d^{1/j}-1)U<\eta/2$, and request enough precision for $\Theta(H_j)$ to evaluate its normalized $j$th root within $\eta/2$. The construction does not require any effective enumeration of spectral points.

**2. Strict queries.** Claim 1 gives the exact equivalence
$$
\exists \phi\in\Delta\ \forall i:\ \phi(G_i)<r_i
\quad\Longleftrightarrow\quad
\exists j\ge1:\ \Theta(H_j)<B^j.
$$
Indeed, the left side is equivalent to $a<1$, and when $a<1$, $d^{1/j}a<1$ for large $j$. If $\Theta$ is computable, dovetail the strict inequalities on the right. Conversely, the case $d=1$ of the proposed procedure semidecides $\Theta(G)<r$. Running it together with the finite-power lower tests $\Theta(G)>r'$ brackets $\Theta(G)$ inside rational intervals of any prescribed width.

## Verification

The reduction uses Zuiddam's duality and the ordinary compatibility of graph disjoint union and strong product with every spectral point. I checked the cases $d=1$ and $a=1$, the latter of which must leave the strict query unanswered. I checked the asymptotic spectrum distance work by de Boer, Buys, and Zuiddam and searched for computability criteria formulated via simultaneous spectral upper thresholds. The argument is an application of the known spectrum theorem, with no literature priority claimed for the power-sum reformulation.

## Dead ends

Relaxing to a finite list of spectrum axioms gives a semialgebraic feasibility problem. The minima from these outer approximations converge upward to $a$ by compactness. They can detect that $a>1$, while the semidecision needed here detects $a<1$. This leaves the effective witness problem for actual spectral points open.

## References

- J. Zuiddam, “The asymptotic spectrum of graphs and the Shannon capacity.” [Author preprint](https://arxiv.org/abs/1807.00169).
- D. de Boer, P. Buys, and J. Zuiddam, “The asymptotic spectrum distance, graph limits, and the Shannon capacity.” [Author preprint](https://arxiv.org/abs/2404.16763).
