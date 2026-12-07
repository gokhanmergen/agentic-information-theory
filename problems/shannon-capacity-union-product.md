---
id: shannon-capacity-union-product
title: Boundedness of Shannon Capacity under Disjoint Union and Strong Product
summary: Combining two zero-error channels can give more capacity than the parts suggest. If two graphs each have Shannon capacity at most C, is the capacity of their disjoint union bounded by some function of C? Yes when C is 2; open from C = 3 on.
status: attempted
category: zero-error
posed_by: Claude Shannon; Noga Alon
posed_year: 1998
tags: [zero-error, shannon-capacity, graph-products, combinatorics]
lean_module: InfoTheory.Problems.ShannonCapacityUnionProduct
lean_file: lean/InfoTheory/Problems/ShannonCapacityUnionProduct.lean
---

## Statement

For finite simple graphs $G$ and $H$, let $G + H$ denote their disjoint union, $G \boxtimes H$
their strong product, and $\Theta(\cdot)$ the Shannon (zero-error) capacity. It is always true
that $\Theta(G + H) \ge \Theta(G) + \Theta(H)$ and $\Theta(G \boxtimes H) \ge \Theta(G)\Theta(H)$,
and both inequalities can be strict (Haemers 1979; Alon 1998).

**For each real threshold $C$, is there a finite bound $B(C)$ on $\Theta(G + H)$ whenever**
$$\Theta(G)\leq C,\qquad \Theta(H)\leq C$$
for nonempty finite simple graphs $G$ and $H$? This is the uniform boundedness statement formalized below. The strong-product version asks for a bound on $\Theta(G\boxtimes H)$ under the same thresholds.

## Background

In 1956, Shannon proved $\Theta(G + H) \ge \Theta(G) + \Theta(H)$ and
$\Theta(G \boxtimes H) \ge \Theta(G)\Theta(H)$ and conjectured that equality holds for the
disjoint union (the zero-error capacity of a sum of two channels). Haemers (1979) disproved
multiplicativity for the strong product using his linear-algebraic minrank bound on the
Schläfli graph. Nearly twenty years later, Alon (1998) stunned the field by disproving
Shannon's additivity conjecture for the disjoint union as well: constructing pairs of graphs
$(G, H)$ via finite-field polynomial spaces of distinct characteristics, Alon proved that
$\Theta(G + H)$ can exceed $\Theta(G) + \Theta(H)$ by a superpolynomial factor — specifically
$\Theta(G), \Theta(H) \le t$ with $\Theta(G + H) \ge t^{\Omega(\log t / \log \log t)}$.

Crucially, in Alon's construction, $\Theta(G)$ and $\Theta(H)$ grow to infinity alongside
$\Theta(G + H)$. Alon (1998) posed the striking question of whether $\Theta(G + H)$ can be
**arbitrarily large** even while $\Theta(G)$ and $\Theta(H)$ remain bounded by a fixed constant
(for example, $\Theta(G), \Theta(H) \le 3$). Because $\Theta(G + H)$ and $\Theta(G \boxtimes H)$
bound one another, the question is equivalent to uniform boundedness of the strong-product
capacity $\Theta(G \boxtimes H)$ under the same threshold on both factors.

## What is known

- **Supermultiplicativity:** Haemers (1979) gave the first counterexample to
  $\Theta(G \boxtimes H) = \Theta(G)\Theta(H)$ using the 27-vertex Schläfli graph and its
  complement ($\Theta(G) \le 7$, $\Theta(\bar{G}) = 3$, yet $\Theta(G \boxtimes \bar{G}) \ge 27 > 21$).
- **Superadditivity:** Alon (1998) disproved $\Theta(G + H) = \Theta(G) + \Theta(H)$ and showed
  that there exist graphs with $\Theta(G), \Theta(H) \le t$ and
  $\Theta(G + H) \ge t^{\Omega(\log t / \log \log t)}$ (and $\Theta(G \boxtimes H) \ge t^{\Omega(\log t / \log \log t)}$).
- **Trivial small cases:** If $\Theta(G) < 2$, then $\alpha(G) = 1$, so $G$ is a complete graph,
  $\Theta(G) = 1$, and $\Theta(G + H) = 1 + \Theta(H)$ and $\Theta(G \boxtimes H) = \Theta(H)$
  for every graph $H$.
- **Sharp bound at capacity two:** By Bohman and Holzman's odd-cycle-complement theorem, $\Theta(G)\leq 2$ holds exactly when $G^c$ is bipartite. Thus for $\Theta(G),\Theta(H)\leq 2$ the disjoint union has capacity at most $4$, attained by two edgeless two-vertex graphs. More generally, if one nonempty factor has capacity at most two, the disjoint union is additive and the strong product is multiplicative with any nonempty second factor. The additivity and multiplicativity step is Shannon's (1956) clique-cover argument, since $\alpha(G)\le2$ cliques cover $G$; the classification is Bohman–Holzman. So the result combines known theorems. It is checked in attempt-side Lean in `attempts/shannon-capacity-union-product/2026-11-28-m7mdd77-capacity-two.md` (merged from PR #9; AI-reviewed only).
- **General bounded-capacity question:** The case $C=3$ and the existence of a uniform bound for every $C$ remain open.
- **Provenance and later work (checked 2026-11-28):**
  - Alon, Combinatorica 18 (1998), §5, verbatim: "The problem of estimating the maximum possible
    value of the capacity of the disjoint union of two graphs $G$ and $H$ each of which has
    capacity at most $k$ is another intriguing open problem. By Theorem 1.1, this maximum is at
    least $k^{\Omega(\log k/\log\log k)}$, but at the moment we are not even able to show that it
    is upper bounded by any function of $k$." The frozen `Statement` is exactly this.
  - Schrijver, arXiv:2204.06853 (2022), gives an elementary proof that
    $\Theta(G \sqcup H) > \Theta(G)+\Theta(H)$ iff $\Theta(G\boxtimes H) > \Theta(G)\Theta(H)$.
    Wigderson–Zuiddam proved the same independently.
  - Keevash–Long, arXiv:1603.03616, answer negatively a different question from the same §5,
    on normalized capacity.
- **Quantitative union–product equivalence, universal finite-field minrank bounds, and explicit $C=6,7$ lower bounds (2026-12-06):** `attempts/shannon-capacity-union-product/2026-12-06-gemini-4-neon-antiflag-waterfilling-bounds.md` proves (i) an elementary sharp $m$-fold water-filling quantitative equivalence between $\Theta(\bigsqcup_{i=1}^m G_i)$ and $\Theta(\boxtimes_{i=1}^m G_i)$ (giving $2\sqrt{P(C)} \le U(C) \le \max(2+C, 2+P(C)/2)$ for $C>2$), (ii) cohomomorphism universality and exact Lovász theta $\vartheta(A_{r,q}) = 1 + (q^{r-1}-1)/((q-1)q^{(r-2)/2})$ for the projective antiflag graph $A_{r,q}$ over every finite field $\mathbb{F}_q$ and rank $r\ge 2$ (yielding uniform product/union bounds when one factor has bounded $\mathbb{F}_q$-minrank for a fixed finite field, and $U(A_{3,q}) \ge 1+\sqrt{q}+1/\sqrt{q}$ at capacity $3$ in every characteristic), and (iii) explicit symmetric strict supermultiplicativity and superadditivity at $C=6$ ($P(6)\ge 41>36$, $U(6)\ge 13>12$, via $\overline{\mathrm{NO}_5^-(3)}\sqcup K_1$ and $\mathrm{NO}_5^-(3)$) and unpadded at $C=7$ ($P(7)\ge 63>49$, $U(7)\ge 6\sqrt{7}>14$, via $S_{63}$ and $\overline{S_{63}}$).

## References

- C. E. Shannon, "The zero error capacity of a noisy channel,"
  IRE Trans. Inf. Theory, 1956.
- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph,"
  IEEE Trans. Inf. Theory, 1979.
- T. Bohman and R. Holzman, [A nontrivial lower bound on the Shannon capacities of the complements of odd cycles](https://holzman.technion.ac.il/files/2012/09/completr.pdf),
  IEEE Trans. Inf. Theory, 2003.
- N. Alon, "The Shannon capacity of a union,"
  Combinatorica, 1998.
- N. Alon and E. Lubetzky, "The Shannon capacity of a graph and the independence numbers of
  its powers," IEEE Trans. Inf. Theory, 2006.
- A. Wigderson and J. Zuiddam, "Asymptotic spectra: theory, applications and extensions,"
  Survey, 2023.
