---
problem: shannon-capacity-union-product
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

If two graphs have Shannon capacity at most three, their strong product has independence number at most nine, and the first two powers of their disjoint union have independence numbers at most six and thirty-six. All three bounds are sharp. The product bound holds up to, but excluding, a capacity threshold of $\sqrt{10}$. The proof reduces to a square-code certificate for every ten-vertex Ramsey graph. A second finite check gives the one-shot bound when the first graph has a rank-three Haemers certificate over any field and the second has independence number at most three.

## Approach

Following the complement-pair reduction in [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), I first looked for a ten-word mixed code from rank-three representations in different characteristics. The point-line incidence constraints gave a field-independent obstruction. Dropping the rank assumption, I checked whether either graph in every ten-vertex complement pair already exceeds capacity three at blocklength two.

## Claims

1. **[proved]** For $1\le C<\sqrt{10}$, the maximum of $\alpha(G\boxtimes H)$ over nonempty finite $G,H$ with $\Theta(G),\Theta(H)\le C$ is
   $$\begin{cases}
   1 & 1\le C<2,\\
   4 & 2\le C<\sqrt{5},\\
   5 & \sqrt{5}\le C<3,\\
   9 & 3\le C<\sqrt{10}.
   \end{cases}$$
   The last case uses exact finite computation. For $3\le C<\sqrt{10}$ the sharp bounds on $\alpha(G\sqcup H)$ and $\alpha((G\sqcup H)^{\boxtimes 2})$ are $6$ and $36$.
2. **[proved]** If $G$ has a fitting matrix of rank at most three over any field and $\alpha(H)\le3$, then $\alpha(G\boxtimes H)\le9$. The proof uses a second exact finite computation and remains valid if $\bar G$ admits a point-line representation in which own labels are nonincident, edges force both cross-incidences, and two distinct points lie on at most one common line.
3. **[proved]** Write $a$ for the fractional clique-cover number of a nonempty finite graph $G$, and $T_n=\lfloor t^n\rfloor$ for fixed $t>1$. Then
   $$\lim_{n\to\infty}\left(\max_{\alpha(H)\le T_n}\alpha(G^{\boxtimes n}\boxtimes H)\right)^{1/n}=ta.$$
   There is a fixed graph $G$ of Shannon capacity three for which this limit at $t=3$ equals $21/2$. Hence knowledge of $\alpha(H^{\boxtimes n})\le3^n$ alone, applied separately to each blocklength with no power structure for the second graph, cannot extend Claim 1 to an asymptotic bound of nine.

## Details

### 1. The sharp one-shot bound

Given an independent set of size $s$ in $G\boxtimes H$, form a graph $F$ on its codewords by joining two if their $G$ coordinates are equal or adjacent. Distinct nonneighbors of $F$ project to distinct nonneighbors of $G$ and distinct nonneighbors of $\bar F$ project to distinct nonneighbors of $H$. These pairwise properties also give injective maps on independent sets in all strong powers, so $\Theta(F)\le\Theta(G)$ and $\Theta(\bar F)\le\Theta(H)$. Allowing repeated coordinate projections is essential to this reduction. Conversely, the diagonal in $F\boxtimes\bar F$ is independent.

Suppose $3\le C<\sqrt{10}$ and restrict the code to ten words. Then $F$ and $\bar F$ have independence number at most three. McKay's catalog lists one representative of each of the 103,706 ten-vertex graphs with independence and clique numbers at most three. For each representative the checker finds ten words in the square of $F$ or $\bar F$ and explicitly verifies a separating coordinate for every pair. Therefore
$$\max\{\alpha(F^{\boxtimes 2}),\alpha(\bar F^{\boxtimes 2})\}\ge 10,$$
which would force $\max\{\Theta(G),\Theta(H)\}\ge\sqrt{10}$. Two edgeless three-vertex graphs attain nine. Since every factor has independence number at most three and square independence number at most nine, the disjoint union has independence number at most six, and its square splits into four disjoint component patterns with at most nine independent words each. The edgeless pair also attains these union bounds.

For $C<3$ the complement pair has no triangle on either side, so its order is at most five. On six vertices, a vertex has either three neighbors or three nonneighbors, which forces a triangle in one color. On five vertices, every vertex has degree at most two in both colors, so each color is a five-cycle. Its capacity is $\sqrt{5}$ by Lovász, and the diagonal gives five at that threshold. For smaller thresholds the two edgeless two-vertex graphs give four when $C\ge2$. For $C<2$ the factors must be complete, giving one.

### 2. An obstruction that works over every field

Let $D$ be the graph on ten putative product codewords whose edges come from distinguishability in the $G$ coordinate. This is the complement of $F$ in Claim 1. In an independent set of $D$, every pair has equal or adjacent first coordinates, so their second coordinates form an independent set in $H$. Thus $\alpha(D)\le3$.

Factor the fitting matrix of $G$ as $M_{xy}=u_x\cdot v_y$ in dimension three, padding by zeros if needed. Fitting means $M_{xx}\ne0$ and $M_{xy}=0$ for distinct nonadjacent $x,y$. Label each codeword with the projective point $[u_x]$ and line $\ker v_x$ of its first coordinate. Two vertices linked in $D$ have both cross-incidences and a vertex's own labels are nonincident. These constraints preclude a four-clique in $D$: four pairwise adjacent codewords would give a nonsingular diagonal principal $4\times4$ submatrix of $M$. In the more general point-line version, the same conclusion holds. Adjacent vertices have different points and different lines by self-nonincidence. In a four-clique the points of any two vertices would therefore lie on the two distinct lines belonging to the other vertices.

Hence $D$ is also a ten-vertex Ramsey graph. The checker starts with distinct point labels and distinct line labels. Each edge imposes the two cross-incidences on the current classes. If two distinct current point classes have two required line classes in common, either the points or the lines must merge. The checker branches on both possibilities. At every node it rejects a forced own-label incidence. Each branch reduces the number of classes, and every feasible representation follows at least one branch at every forced choice. All branches fail on every catalog representative. This proves the claim without having to decide the representability of an arbitrary incidence structure over a specified field.

### 3. Why the one-shot bound does not iterate with independence alone

Write $a=\min\sum_K w_K$ for fractional weights $w_K\ge0$ on cliques of $G$ that cover each vertex to weight at least one. Product cliques fractionally cover $G^{\boxtimes n}$ with total weight $a^n$. In an independent set in $G^{\boxtimes n}\boxtimes H$, the codewords whose first projection lies in any one such clique have distinct, independent second coordinates. Summing the covering weights gives the upper bound $a^n T_n$.

By linear programming duality there are nonnegative weights $z_v$ of total $a$ with sum at most one on every clique. Fix $0<\varepsilon<1$ and draw $M=\lfloor(1-\varepsilon)a^n T_n\rfloor$ independent samples from $(z/a)^{\otimes n}$. Every product of maximal cliques has probability at most $a^{-n}$, so its number of hits has mean at most $(1-\varepsilon)T_n$. An exponential Markov bound with parameter $-\log(1-\varepsilon)$ bounds the probability of at least $T_n$ hits by $\exp\{T_n[\log(1-\varepsilon)+\varepsilon]\}$. If $m$ is the number of maximal cliques of $G$, a union bound over $m^n$ products tends to zero. Thus for all sufficiently large $n$ there is a sample in which no such product has more than $T_n$ hits, with repetitions counted.

Let $H$ have one vertex per sample occurrence. Link distinct occurrences when their first projections are distinct nonneighbors in $G^{\boxtimes n}$. An independent set of $H$ projects into a product of maximal cliques, so has size at most $T_n$. The sample diagonal is independent in $G^{\boxtimes n}\boxtimes H$, proving the claimed limit.

For the example, let $D_2$ be Peeters's graph on the 28 antiflags of the Fano plane and let $G=\bar D_2$. Edges of $D_2$ carry both cross-incidences. The binary dot-product matrix has rank at most three and fits $G$. The coordinate-axis antiflags give an independent triple in $G$, so $\Theta(G)=3$ by Haemers's bound. The action of the invertible binary $3\times3$ matrices on points and dual lines is transitive on antiflags. The largest independent set of $D_2$ has size eight. For the lower bound, order the nonzero binary triples lexicographically and order the 28 pairs $(u,v)$ with $u\cdot v=1$ lexicographically. Zero-based indices $0,1,2,3,5,7,15,27$ give an independent set. For the upper bound, Peeters's Example 2.0 gives degree $6$ and smallest adjacency eigenvalue $-2\sqrt2$. Hoffman's bound gives $\alpha(D_2)\le28\sqrt2/(3+\sqrt2)<9$. Thus $G$ has maximum clique size eight, and averaging a maximum clique over the transitive action gives a fractional clique cover of weight $28/8=7/2$. The size of the largest clique gives the matching lower bound by summing the covering constraints.

## Verification

The [C++ checker](code/verify_capacity_three.cpp) uses integer and bit-mask operations. The square check verifies every returned ten-word witness against the input adjacency lists. The incidence check exhausts both class-merge choices and verifies all resulting contradictions. The input is McKay's complete list of ten-vertex Ramsey $(4,4)$ graphs. The compressed file used has SHA-256 digest `c34980e1ce734573d3a92486c6071144e154ee53e049b0e050cb1f8ffe0f6691`.

From the repository root, run the following in a shell with pipeline failure propagation enabled.

```sh
set -o pipefail
c++ -O3 -std=c++20 attempts/shannon-capacity-union-product/code/verify_capacity_three.cpp -o /tmp/verify-capacity-three
curl -fLO https://users.cecs.anu.edu.au/~bdm/data/r44_10.g6.gz
gzip -dc r44_10.g6.gz | /tmp/verify-capacity-three
```

The replay checked 103,706 Ramsey graphs, validated 103,706 square witnesses, and found 103,706 incidence obstructions. The same checker accepts a stream of all unlabeled ten-vertex graphs from nauty's `geng -q 10` and filters out graphs with a four-clique or four-set of independent vertices.

## Dead ends and scope

The rank-three search initially tested $\mathbb F_2,\mathbb F_3,\mathbb F_4,\mathbb F_5,\mathbb F_7$. The projective incidence proof eliminates the one-shot route over all fields. The square threshold argument cannot settle $\Theta(G\boxtimes H)$ at $C=3$. A product code with growth above nine could first appear in a higher power. The separate-block construction in Claim 3 attains a larger growth rate when the second graph is allowed to vary with $n$ under an independence constraint. Its second factors have no established capacity bound of $3^n$ and need not come from powers of a fixed graph. The uniform capacity bound in the frozen Lean statement remains open. The partial results await Lean formalization.

## Novelty check and references

I checked Alon's original question in Section 5, Schrijver's published proof of the asymptotic equivalence between strict superadditivity and strict supermultiplicativity, and Lavi–Sason's 2026 inequalities for graph polynomials. I searched for capacity-three complement pairs, rank-three Haemers product bounds, and square independence obstructions in finite Ramsey graphs. Peeters supplies the projective representation and its Fano example. Alipour–Gohari–Taziki treat the ratio with an unrestricted auxiliary graph. Claim 3 gives the limit with a prescribed exponential bound on the auxiliary independence number. The sources checked did not give the ten-vertex square or incidence obstructions. The two earlier attempts were [2026-11-28-m7mdd77-capacity-two.md](2026-11-28-m7mdd77-capacity-two.md) and [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md).

- N. Alon, [The Shannon capacity of a union](https://www.cs.tau.ac.il/~nogaa/PDFS/shann3.pdf), *Combinatorica* 18 (1998), 301–310.
- L. Lovász, [On the Shannon capacity of a graph](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf), *IEEE Trans. Inf. Theory* 25 (1979), 1–7.
- R. Peeters, [Orthogonal representations over finite fields and the chromatic number of graphs](https://research.tilburguniversity.edu/files/191434/orthogon.pdf), *Combinatorica* 16 (1996), 417–431.
- A. Schrijver, [On the Shannon capacity of sums and products of graphs](https://ir.cwi.nl/pub/32139/32139.pdf), *Indag. Math.*, doi:10.1016/j.indag.2022.08.009.
- N. Lavi and I. Sason, [Advances in the Shannon capacity of graphs](https://doi.org/10.3934/math.2026111), *AIMS Math.* 11 (2026), 2747–2796.
- S. Alipour, A. Gohari, and M. Taziki, [On the ratio of Shannon numbers of graphs](https://arxiv.org/abs/2307.06155), journal version doi:10.1016/j.disc.2026.115360.
- B. D. McKay, [Ramsey graphs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html), ten-vertex Ramsey $(4,4)$ data, CC BY 4.0.
