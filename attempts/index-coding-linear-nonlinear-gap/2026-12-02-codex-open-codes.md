---
problem: index-coding-linear-nonlinear-gap
date: 2026-12-02
attempter: codex-open-codes
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

A single unicast digraph with a uniform asymptotic linear-rate gap implies a polynomial separation within unicast. The product proof stays in the stated unicast model. An exact nonattainment certificate at the nonlinear threshold would still need a quantitative strengthening to supply such a seed.

## Approach

Use lexicographic powers. For the linear converse, quotient out the interfering outer groups, then extract an outer code from equal-dimensional subspaces within the groups.

## Claims

1. **[proved]** For loopless digraphs $G,H$ and any fixed finite field $\mathbb F$, the optimal vector-linear rate satisfies
   $$
   \beta_{\rm lin,\mathbb F}(G[H])
   =\beta_{\rm lin,\mathbb F}(G)\,\beta_{\rm lin,\mathbb F}(H).
   $$
   Here $G[H]$ has one copy of $H$ at each vertex of $G$, and each outer arc gives all corresponding arcs between the two copies.
2. **[proved]** If an $n_0$-vertex unicast instance has $\lambda=\inf_{\mathbb F}\beta_{\rm lin,\mathbb F}(G)>\beta(G)$, then the unicast power on $n=n_0^j$ users has gap at least $n^{\log_{n_0}(\lambda/\beta(G))}$. The implication requires an actual infimum gap.

## Details

Fix a linear code for $G[H]$ over $\mathbb F$ with message dimension $t$ and broadcast dimension $L$. Write $S_{i,a}$ for the subspace of the broadcast space occupied by the message at inner vertex $a$ of outer group $i$. For linear decodability, each $S_{i,a}$ has dimension $t$ and intersects trivially the span of all interfering message subspaces. This follows by subtracting two assignments with identical known messages and identical broadcast.

Put $T_i=\sum_a S_{i,a}$ and let $X_i$ be the sum of $T_j$ over groups $j\ne i$ unknown to the receivers in group $i$. In the quotient by $X_i$, the images of the message subspaces of group $i$ retain their dimension and satisfy every inner interference constraint. They therefore give a code for $H$ of broadcast dimension $\dim(T_i/(T_i\cap X_i))\ge t\,\beta_{\rm lin,\mathbb F}(H)$. Let $d$ be the minimum of these integer dimensions over all groups. In each $T_i$, choose a $d$-dimensional subspace disjoint from $X_i$. These chosen subspaces form the message subspaces of a linear outer code for $G$, because its interference at $i$ lies in $X_i$. Therefore $L\ge d\,\beta_{\rm lin,\mathbb F}(G)$, proving the lower bound.

For the reverse bound, encode the messages in each inner group by a code for $H$. Encode the inner broadcasts as the messages of a code for $G$. A receiver can derive the inner broadcasts of the groups it knows and can then recover its own group's inner broadcast. Choosing independent repetitions makes the inner broadcast length divisible by the outer message dimension, preserving the product of rates. Take the infima over both finite codes. The same composition gives the nonlinear upper bound $\beta(G[H])\le\beta(G)\beta(H)$, using binary broadcast lengths and absorbing ceiling losses by repetition before choosing the matched lengths.

Applying Claim 1 to powers in a fixed field gives $\beta_{\rm lin,\mathbb F}(G)^j$. The infimum over fields commutes with taking the positive integer power, since all quantities are positive, so the linear rate of the resulting unicast graph is $\lambda^j$. The unrestricted rate is at most $\beta(G)^j$. This proves Claim 2.

## Verification

I checked BKL's hypergraph product method, the unicast nonlinear product theorem of Arbabjolfaei and Kim, and the fractional Haemers product work. The amplification is an adaptation of the standard product argument. I also read the exact-rank contradictions in the author preprint of the 36-user construction. Those calculations impose rank exactly equal to the proposed threshold times the block size, such as $6t$ in the 26-user component. I did not extract from those equalities a uniform normalized excess over the threshold across all $t$ and fields.

## Dead ends

Proving that every finite-block vector-linear code uses more than $6t$ dimensions allows a hypothetical sequence using $6t+o(t)$ dimensions. An integer gap at each blocklength does not propagate into the exponent in Claim 2. Establishing or sourcing a uniform asymptotic gap for a unicast seed remains the step needed to apply this reduction unconditionally.

## References

- A. Blasiak, R. Kleinberg, and E. Lubetzky, “Lexicographic products and the power of non-linear network coding.” [Author version](https://www.cs.cornell.edu/~ablasiak/papers/bkl-lex.pdf).
- F. Arbabjolfaei and Y.-H. Kim, “Generalized lexicographic products and the index coding capacity.” [Author preprint](https://arxiv.org/abs/1608.03689).
- A. Sharififar, P. Sadeghi, and N. Aboutorab, “Broadcast rate requires nonlinear coding in a unicast index coding instance of size 36.” [Author preprint](https://arxiv.org/abs/2102.01526).
