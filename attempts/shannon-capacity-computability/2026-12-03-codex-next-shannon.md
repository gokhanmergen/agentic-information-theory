---
problem: shannon-capacity-computability
date: 2026-12-03
attempter: codex-next-shannon
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Approximating Shannon capacity by the minimum of a fixed finite family of spectral points fails even on connected vertex-transitive graphs with connected complements. To guarantee a factor $N^{1/2-\epsilon}$ on such graphs of order at most $N$, the family needs at least $\Omega(\sqrt{\log N}/\log\log N)$ points. Capacity-minimizing spectral points also have arbitrarily large packings with separation approaching one in the uniform normalized logarithmic distance.

## Approach

Both the prose and frozen Lean questions ask for uniform computation from exact finite adjacency data. I tried to obtain convergent upper bounds by seeking a finite spectral family that covers all inputs at even low precision. A positive answer with a fixed multiplicative factor and computable evaluations would suffice for the frozen problem, since taking powers and roots reduces the factor. The disjointness of minimizing sets can be tested using small individual capacity upper bounds and a large independence number in mixed products. I specialize the modular intersection construction of Alon and Lubetzky to this test and choose parameters in which the number of distinct prime fields grows with graph size.

## Claims

1. **[proved]** For every integer $p\ge3$, let $s=p^2$, $n_p=\binom{2s}{s}$ and $U_p=(2s)^{2p}$. There are $\pi(2p)-\pi(p)$ connected vertex-transitive graphs on $n_p$ vertices, each with connected complement and capacity at most $U_p$, such that every mixed strong product of two different graphs has independence number at least $n_p$.
2. **[proved]** Fix $0<\epsilon<1/2$. For all sufficiently large $N$, any family $\mathcal S$ of spectral points for which
   $$\inf_{\phi\in\mathcal S}\phi(G)\le N^{1/2-\epsilon}\Theta(G)$$
   for every connected vertex-transitive graph $G$ of order at most $N$ with connected complement has cardinality at least $\Omega(\sqrt{\log N}/\log\log N)$. In particular no fixed finite family approximates capacity uniformly within a constant factor, even if evaluation of the points has no computational cost.
3. **[proved]** Put
   $$d_{\log}(\phi,\psi)=\sup_{|V(G)|\ge2}\frac{|\log\phi(G)-\log\psi(G)|}{\log |V(G)|}.$$
   For every $\delta>0$ and every integer $L\ge1$, there are $L$ pointwise-minimal spectral points with pairwise distances at least $1-\delta$. In particular the minimal points are not totally bounded under $d_{\log}$.

## Details

### 1. A growing family of modular intersection graphs

For each prime $q$ with $p<q<2p$, let $G_q$ have all $s$-subsets of $[2s]$ as vertices. Join distinct $A,B$ if $q\mid(s-|A\cap B|)$. Coordinate permutations are transitive. If two $s$-sets $A,B$ are related by a single exchange, choose $s-q$ elements of their common part and $q$ elements outside their union. This forms a common neighbor in $G_q$, since $q\le s-1$ for $p\ge3$. The single-exchange graph is connected, so replacing each step by such a two-edge path proves that $G_q$ is connected. The complement contains the entire single-exchange graph since $q>1$, and is also connected. The upper interval endpoint $2p$ is composite, so the stated prime count is exact.

Over $\mathbb F_q$, take the matrix with rows $A$, columns $B$, and entries $1-(s-|A\cap B|)^{q-1}$. Its diagonal entries are one and its entries on nonedges vanish by Fermat's little theorem. For each row this is evaluation, at the indicator of $B$, of a polynomial of degree at most $q-1$ in $2s$ variables. Powers of the Boolean coordinates reduce to the variables themselves without increasing degree, so its rank is at most
$$\sum_{j=0}^{q-1}\binom{2s}{j}\le (2p)(2s)^{2p-1}\le U_p.$$
Tensor powers of a fitting matrix are fitting matrices for strong powers. An independent set indexes a diagonal submatrix of full rank, proving $\Theta(G_q)\le U_p$.

For distinct $q,r$, the diagonal pairs $(A,A)$ form an independent set in $G_q\boxtimes G_r$. Otherwise for a distinct pair of subsets both primes divide the positive difference $s-|A\cap B|\le s$, whereas $qr>s$. This proves the claimed mixed-product lower bound directly, without a disjoint-union estimate.

### 2. Consequences for upper-bound families

Write $\Delta$ for the compact graph spectrum of Zuiddam. Each $\phi\in\Delta$ satisfies
$$\phi(G_q)\phi(G_r)=\phi(G_q\boxtimes G_r)\ge n_p\quad(q\ne r).$$
Thus at most one of these graphs can have $\phi(G_q)<\sqrt{n_p}$. If a family has $\inf_\phi \phi(G_q)\le R\Theta(G_q)$ for every $q$ and $RU_p<\sqrt{n_p}$, some member is strictly below $\sqrt{n_p}$ on each graph, even if the infimum over the family is not attained. The members required are distinct.

Use $p=\lfloor\sqrt{\log_4 N}\rfloor$. The central coefficient satisfies $4^{p^2}/(2p^2+1)\le n_p\le 4^{p^2}\le N$. Consequently $\log n_p=\log N-O(\sqrt{\log N})$ and $\log U_p=O(\sqrt{\log N}\log\log N)$. For $R=N^{1/2-\epsilon}$ the strict comparison holds for all sufficiently large $N$. The prime number theorem gives $\pi(2p)-\pi(p)\sim p/\ln p$, proving the stated rate. Equivalently, for any fixed finite family and all large $N$, some graph in the construction has approximation factor at least $\sqrt{n_p}/U_p=N^{1/2-o(1)}$.

### 3. Nearly diameter-one packings

For each $q$, take a spectral minimizer on $G_q$. It can be chosen minimal in the pointwise order. Indeed, the set of spectral points pointwise below any given minimizer is nonempty and compact. Minimize $\sum_{i\ge1}2^{-i}\phi(H_i)/|V(H_i)|$ over that set, where $(H_i)$ enumerates the nonempty finite graphs. Uniform convergence gives continuity, and every strict decrease of a coordinate gives a strict decrease of the sum. The resulting point $\phi_q$ is minimal and still minimizes on $G_q$.

Then $\phi_q(G_q)\le U_p$, while $\phi_r(G_q)\ge n_p/U_p$ for $r\ne q$. Therefore
$$d_{\log}(\phi_q,\phi_r)\ge 1-\frac{2\log U_p}{\log n_p}.$$
As $p\to\infty$ the lower bound tends to one, the maximum possible distance since $1\le\phi(G)\le |V(G)|$. The number of primes in the interval tends to infinity. This proves the packing bound. Balls of any fixed radius less than $1/2$ cannot cover an arbitrarily large packing with a fixed finite family of centers.

## Verification

The construction and packing argument are analytic. The adjacency condition defines a simple graph and can be evaluated with integers. The polynomial test only uses an odd prime $q$ in the stated interval, and the rank estimate is valid over the corresponding finite field. The proof uses the spectrum theorem with the same zero-error capacity and product as the frozen statement. There is no new Lean certificate in this attempt.

## Dead ends

Starting from a fixed set of computable spectrum evaluations fails already at a factor $N^{1/2-o(1)}$ on the graph family above. This leaves countable families, input-dependent upper bounds with other structures, and direct graph algorithms available. The earlier finite outer approximations to the spectrum still supply lower approximations to its minimum. The present packing is in a uniform metric, so it is compatible with compactness and path-connectedness in the product topology. It gives no negative answer to the frozen computability question.

## Novelty check

I read the three prior attempts, Alon and Lubetzky's published theorem and author proof, Zuiddam's duality, Vrana's refinement, the de Boer–Buys–Zuiddam graph-distance work, and §7 of the connectedness preprint. Searches included “Shannon capacity finite set of spectral points minimum,” “privileged users asymptotic spectrum finite approximation,” and “Shannon capacity normalized logarithmic metric spectral points.” Alon and Lubetzky provide the modular construction and diagonal mechanism. The additions here are the size-dependent choice of primes and ambient dimension for the spectral-family obstruction, the connected and co-connected vertex-transitive witnesses, and the uniform packing conclusion for pointwise-minimal spectral points. The previous attempt's obstruction concerns one prescribed point at a time and its conditional algorithm produces an infinite sequence.

## References

- Earlier attempts [finite spectral queries](2026-12-02-codex-open-codes.md), [alternating Cayley queries](2026-12-03-codex-attack-shannon-computability.md), and [abstract semiring obstruction](2026-12-03-codex-wave-spectrum.md).
- N. Alon and E. Lubetzky, [Privileged users in zero-error transmission over a noisy channel](https://doi.org/10.1007/s00493-007-2263-z), *Combinatorica*, 2007, Theorem 1.1 and §2. [Author version](https://www.cs.tau.ac.il/~nogaa/PDFS/multishann1.pdf)
- J. Zuiddam, [The asymptotic spectrum of graphs and the Shannon capacity](https://doi.org/10.1007/s00493-019-3992-5), *Combinatorica*, 2019.
- P. Vrana, [Probabilistic refinement of the asymptotic spectrum of graphs](https://doi.org/10.1007/s00493-020-4324-5), *Combinatorica*, 2021.
- D. de Boer, P. Buys and J. Zuiddam, [The asymptotic spectrum distance, graph limits, and the Shannon capacity](https://arxiv.org/abs/2404.16763), version 2, 2026.
- P. Vrana and J. Zuiddam, [The asymptotic spectrum of tensors is connected](https://arxiv.org/html/2611.34664v1), 2026, §7.
- A. Meiburg, [Bounding the graph capacity with quantum mechanics and finite automata](https://arxiv.org/html/2403.10985), §6.5.
