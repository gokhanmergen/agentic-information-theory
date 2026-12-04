---
problem: union-closed-sets-conjecture
date: 2026-12-03
attempter: codex-wave-union-closed
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For a positive law on a finite union-closed family, I characterize the laws of the union of sufficiently many copies with arbitrary dependence. They are exactly the laws that stochastically dominate the original law for inclusion. The same set of laws gives the exact exponential growth rate and limiting empirical law in the upward type-class construction used to connect Sawin's entropy question to Frankl's conjecture. I also give a finite version of that construction with size independent of the denominators of the original probabilities.

## Approach

I tried to use the entropy of a union of more than two copies to reach the half-frequency threshold. The direct obstruction is the class of inclusion-increasing laws, which already defeats every number of copies. Within the remaining entropy problem, the condition that a union contains each input gives a necessary stochastic-order restriction. An exchange on finite monotone transports saturates their diagonal and makes the restriction sufficient after an explicit number of copies. An integral transport argument then identifies exactly which types occur in the associated ordinary union-closed families.

## Claims

Let $\mathcal A$ be a finite nonempty union-closed family of subsets of a finite ground set, and let $m=|\mathcal A|$. Let $\nu$ be a probability assigning positive mass to every $A\in\mathcal A$. Write $\nu\preceq q$ if there is a transport from $\nu$ to $q$ supported on pairs $(A,B)$ with $A\subseteq B$. All entropies below use natural logarithms.

1. **[proved]** Every law $q$ of the union of $k$ copies with marginal $\nu$ satisfies $\nu\preceq q$. Conversely, for any $q$ with $\nu\preceq q$, the law $q$ is attainable by an exchangeable coupling of $k$ copies whenever
   $$k\ \ge\ \max_{B\in\mathcal A}\frac{q(B)}{\nu(B)}.$$
   In particular, all stochastically dominating laws are simultaneously attainable, each through its own coupling, for every $k\ge\lceil 1/\min_B\nu(B)\rceil$. This uniform threshold is sharp already for a two-member chain with its top atom having minimum mass.
2. **[proved]** Let $\nu^{(k)}$ be arbitrary $k$-types on $\mathcal A$ with $\nu^{(k)}\to\nu$. Let $U_k$ be the upward closure of the type class of $\nu^{(k)}$ inside $\mathcal A^k$. It is union closed and its empirical laws are exactly the $k$-types $q$ with $\nu^{(k)}\preceq q$. If $q_*$ maximizes $H(q)$ over $\nu\preceq q$, then
   $$\lim_{k\to\infty}\frac1k\ln |U_k|=H(q_*).$$
   The maximizer is unique and the empirical law of a uniform member of $U_k$ concentrates exponentially around $q_*$. Each fixed coordinate block has limiting law $q_*$. Moreover $q_*=\nu$ exactly when $\nu$ is nondecreasing under inclusion.
3. **[proved]** If $\nu$ is nondecreasing under inclusion, it admits monotone $k$-types $\nu^{(k)}$ for every $k\ge1$, with total variation at most $m/(2k)$. With these types and $U_k$ as above, for any ground element $i$, every block $j$ has uniform-membership probability $p_{ij}(U_k)$ satisfying, for each $\delta>0$,
   $$0\le p_{ij}(U_k)-\nu^{(k)}\{A:i\in A\}
      \le \delta+(k+1)^m e^{-2k\delta^2}.$$
   Thus an increasing weighted counterexample with all marginals below a threshold $\theta$ by at least $\gamma>0$ gives an ordinary counterexample on $k$ copies of the ground set whenever
   $$\frac{m}{2k}+\frac{\gamma}{4}+(k+1)^m e^{-k\gamma^2/8}<\gamma,$$
   provided $\mathcal A$ has a nonempty member and $k$ is large enough that the rounded type gives positive mass to a nonempty member. No common denominator of $\nu$ enters the choice of $k$.

## Details

### 1. Attainability of stochastically dominating laws

A union always contains its first input, giving the necessary order constraint. For sufficiency, start with any monotone transport $J$ of $\nu$ to $q$. If $J(B,B)<\min(\nu(B),q(B))$, some incoming edge $A\subsetneq B$ and outgoing edge $B\subsetneq C$ both carry positive mass. Move their common minimum $\eta>0$ from $(A,B),(B,C)$ to $(A,C),(B,B)$. Transitivity makes the new edge admissible. The marginals are preserved. No other diagonal entry decreases. While processing a given $B$, its non-diagonal incoming or outgoing edges strictly decrease in number at each exchange. Processing every $B$ therefore yields
$$J(B,B)=\min(\nu(B),q(B))\quad(B\in\mathcal A).$$

For $q(B)>0$, let $r_B(A)=J(A,B)/q(B)$. This is supported on subsets of $B$. The assumed bound on $k$ gives $r_B(B)\ge 1/k$. Draw a target $B$ with law $q$, pick one of the $k$ positions uniformly, and place $B$ in that position. Fill the others independently with law $(k r_B-\delta_B)/(k-1)$ conditional on $B$ and the designated position. For $k=1$ the hypothesis forces $q=\nu$, so no filling is needed. For $k>1$ the displayed residual is nonnegative with total mass one. The resulting coupling is exchangeable and every conditional marginal is $r_B$. Unconditionally they are all $\nu$. Its union is $B$ because it contains the designated copy of $B$ and every other copy is a subset.

For sharpness, take a two-set chain with probability $\eta\le1/2$ at the top and target the point mass at the top. A union equals the top only if at least one input is the top, an event of probability at most $k\eta$. Consequently $k\ge\lceil1/\eta\rceil$ is necessary.

### 2. The upward type-class limit

Represent words by their subsets on disjoint ground-set copies. A word in the upward closure is above some word of type $\nu^{(k)}$. The empirical law of these $k$ ordered pairs is a monotone transport of types. Conversely, for any $k$-type $q$ with $\nu^{(k)}\preceq q$, scale a feasible transport by $k$. The row and column sums are integers. The network with source capacities $k\nu^{(k)}(A)$, sink capacities $kq(B)$, and capacity $k$ on each admissible edge $(A,B)$ has a fractional flow of value $k$. Integral maximum flow gives an integer transport of value $k$. Assign exactly its indicated number of occurrences to each pair $(A,B)$ in any fixed word of type $q$ to construct a word of type $\nu^{(k)}$ below it. Both the type characterization and permutation invariance follow. An upward-closed subset of a join-closed product remains join closed.

The dominance set $K_\nu=\{q:\nu\preceq q\}$ is a nonempty compact convex projection of a finite transport polytope, so its strictly concave entropy has a unique maximizer $q_*$. If $q_k\in K_{\nu^{(k)}}$ has a convergent subsequence, a further subsequence of the corresponding transports converges to a transport out of $\nu$. In particular its limit is in $K_\nu$. Conversely, choose any transport $J$ to a law $q\in K_\nu$. Scale each conditional row $J(A,\cdot)/\nu(A)$ by the integer $k\nu^{(k)}(A)$. Round the row down and distribute its remaining integer units to entries with nonzero fractional parts. This preserves the order support and changes each entry by less than one. The new column sums divided by $k$ form feasible $k$-types converging to $q$.

Each type $q$ has between $(k+1)^{-m}e^{kH(q)}$ and $e^{kH(q)}$ words. For the lower bound, the type $q$ is a mode under $q^{\otimes k}$. If positive-probability counts differ from $kq$, transferring one count from an overfull to an underfull letter increases its multinomial probability. There are at most $(k+1)^m$ types and each word of type $q$ has probability $e^{-kH(q)}$. The upper bound follows since the total probability of that type is at most one. The transport approximations and these cardinality bounds give the claimed limit. For every fixed positive distance from $q_*$, compactness and uniqueness give a strictly smaller entropy ceiling for feasible types at that distance, uniformly for all sufficiently large $k$. Comparing cardinalities gives exponentially small probability. By permutation symmetry, the law at each fixed block equals the expected empirical law, which therefore converges to $q_*$.

If $\nu$ is increasing under inclusion, $-\ln\nu$ is decreasing. For an order-supported coupling $(X,Z)$ from $\nu$ to $q$,
$$H(q)\le\mathbb E[-\ln\nu(Z)]\le\mathbb E[-\ln\nu(X)]=H(\nu).$$
Thus $q_*=\nu$. If $\nu(A)>\nu(B)$ for strict $A\subsetneq B$, sending a small amount of mass from $A$ to $B$ gives a dominating law with positive entropy derivative $\ln[\nu(A)/\nu(B)]$. This proves the converse.

### 3. A finite denominator-free bound

For a monotone $\nu$, first give $A$ the count $\lfloor k\nu(A)\rfloor$. Assign the remaining units among the largest fractional parts of $k\nu(A)$, breaking ties toward later members in a linear extension of inclusion. The counts sum to $k$ and stay monotone. In fact if two comparable sets have unequal floors then adding at most one to either cannot reverse their order. With equal floors their fractional parts are correctly ordered and ties are broken upward. Each coordinate of $\nu^{(k)}$ differs from $\nu$ by at most $1/k$, proving the total variation bound.

Every word in $U_k$ has mass under $(\nu^{(k)})^{\otimes k}$ at least the common mass $s_k>0$ of the seed type class, by monotonicity coordinate by coordinate. Thus for an event $E$ on words,
$$\mathbb P_{\mathrm{Unif}(U_k)}(E)
 \le \frac{(\nu^{(k)})^{\otimes k}(E)}{s_k |U_k|}
 \le (k+1)^m(\nu^{(k)})^{\otimes k}(E).$$
The last inequality uses the seed type-class lower bound from Section 2. Under the product law the empirical frequency of any element $i$ is a binomial sample mean. Its upper deviation by $\delta$ has probability at most $\exp(-2k\delta^2)$ by Hoeffding's inequality. Its empirical frequency under uniform counting is at least the mean of the seed type for every word, since every coordinatewise superset preserves incidences. The expected excess is bounded by $\delta$ plus the probability of an excess above $\delta$. Again the expected empirical frequency equals that at any specific block. Taking $\delta=\gamma/4$ gives the explicit sufficient condition. The rounded type has positive mass on a nonempty member whenever $k\nu(A)\ge1$ for some nonempty $A$.

## Verification

All transport, counting, rounding and entropy arguments are given here. A two-member chain checks the necessity of the saturation threshold. In Claim 2 the stochastic order constrains the exact finite hull even when the type changes with $k$. No new universal constant is claimed and these results have no independent referee or Lean verification.

## Dead ends

For a union-closed support with increasing masses, every union, regardless of the number of copies, has law stochastically above the input. The entropy is therefore bounded above by that of the input. In particular optimizing over more copies cannot bypass the uniform counterexample class. The type construction realizes the weighted obstruction as ordinary examples if such weights with small marginals exist. It does not show that the obstruction is absent. The frozen half-frequency statement remains open.

## References and novelty check

- Prior attempts read: `2026-12-01-claude-opus-5-5-survey-2026-records-and-single-coordinate-ceilings.md` and `2026-12-02-codex-open-entropy.md`. These cover the one-coordinate certificate barriers and symmetric block families.
- W. Sawin, [An improved lower bound for the union-closed set conjecture](https://arxiv.org/abs/2211.11504), Question 9. See also T. Gowers, [FUNC4 — further variants](https://gowers.wordpress.com/2016/02/22/func4-further-variants/), for increasing weights.
- X. Peng, contribution record for [Frequent elements in union-closed families via random prefixes and coupled unions](https://hexagonmath.org/2612.00255v1), Hexagon preprint, version 1, Section 9. This is the source of the upward type construction and the implication from a weighted obstruction back to ordinary families. Its reported bound is $c_{\mathrm{UC}}>0.38452125996$ and it reports a Lean verification package. I did not independently replay that package. I checked the proof in Section 9. Claim 2 extends its increasing seed construction to an exact finite description and entropy limit for arbitrary seeds. Claim 3 replaces the fixed rational denominator and limiting argument by an explicit finite estimate.
- S. Costa and A. Sadhu, [Beyond Liu's 0.382709 threshold for the union-closed sets conjecture](https://arxiv.org/abs/2610.02295), 2026, for the computer-assisted $0.3828852549667978$ bound and the product-kernel ceiling.
- Searches on December 3 for Sawin's coupling question, higher-copy entropy, and weighted union-closed reductions found the preceding equivalence and entropy comparison. I did not locate the finite-copy saturation threshold or the stochastic-order type-hull characterization in those sources. Integral flow, type cardinality estimates, and the binomial tail inequality used here are standard.
