---
problem: linear-information-inequality-decidability
date: 2026-12-02
attempter: codex-open-entropy
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

The problem with a normalized violation gap is equivalent to finding a computable bound on the denominator of a finite rational joint law that witnesses half the gap. The same bound is equivalent to computably approximating the normalized almost-entropic cone in Hausdorff distance. Exact validity requires witness bounds without a supplied gap.

## Approach

Enumerate all empirical joint laws of bounded sample size and normalize their entropy vectors by joint entropy. This makes the inner approximants rationally enumerable in the sense needed for effective convex approximation.

## Claims

1. **[proved]** The following are equivalent, uniformly in $n$: (i) computable Hausdorff approximation of $K_n=\{h\in\overline{\Gamma_n^*}:h([n])=1\}$ in the sup norm, (ii) uniform computation of $\min_{h\in K_n}c\cdot h$ to prescribed additive error for rational $c$, (iii) a computable $N(n,\epsilon)$ such that whenever $\|c\|_1\le1$ and $\min_{h\in K_n}c\cdot h\le-\epsilon$, there is a joint law of at most $N(n,\epsilon)$ equally likely labeled outcomes whose normalized entropy vector has $c\cdot h\le-\epsilon/2$.
2. **[proved]** A decider for exact validity would imply (i)–(iii). Exact validity is equivalent to existence of a computable denominator bound $B(n,M)$ for strict violations of any invalid integer inequality with $\|c\|_\infty\le M$, without a supplied gap.

## Details

Let $A_N$ be the convex hull of normalized nonzero entropy vectors of all assignments of $n$ variables on up to $N$ equally likely outcomes. Relabel each alphabet with labels at most $N$, so this is a finite enumeration. Each normalized vector is computable to arbitrary precision, including normalization because a law is constant exactly when all outcome labels agree. Rational finite laws are dense on each fixed simplex. Rescaling a nonzero entropic vector by its joint entropy is allowed in the almost-entropic cone, and by taking entropy vectors converging to a target in $K_n$ and then normalizing, the union of the $A_N$ is dense in $K_n$.

If (i) holds, use the Hausdorff approximation to compare to each $A_N$ until their Hausdorff distance is certified below $\epsilon/2$. Distances between finite convex hulls of rational vectors in sup norm are computable by finitely many linear programs: convexity implies the maximal distance from one polytope to the other is attained at a listed generator. Approximate real generators by rational ones with arbitrarily small guaranteed error first. A search over $N$ and precision halts because the increasing $A_N$ have dense union in compact $K_n$. The violating minimum on $A_N$ is attained at a generator, proving (iii). A direct support comparison also proves (i) implies (ii).

To obtain (i) from (iii), take a rational unit-ball normal $c$ and rational signed threshold $t$. Subtract $t$ from the coefficient of $[n]$, which implements subtraction of $t$ on $K_n$. For $0<\epsilon<1$, take a rational $t$ between $2\epsilon$ and $3\epsilon$ above the true minimum. Since $|t|\le1+3\epsilon$, dividing the shifted vector by 5 gives one-norm at most 1. Its minimum is at most $-2\epsilon/5$, so (iii) gives a generator in $A_{N(n,2\epsilon/5)}$ with original functional value at most $t-\epsilon$. Thus all minima on this hull differ from the true minima by at most $2\epsilon$. This is uniform over rational normals and hence over all real normals of norm at most 1 by continuity. A closed convex set is determined by its support: the sup-norm Hausdorff distance of compact convex sets equals the maximum support discrepancy on the unit one-norm ball, by Minkowski addition of a sup-norm ball and separation. Now the finite approximation follows by rationally approximating the generators. The same support identity shows (ii) implies (i): enumerate $N$ and compare supports on increasingly fine rational nets of the unit one-norm ball. Each support is one-Lipschitz there in one-norm because every entropy coordinate is in $[0,1]$, so the comparisons certify a uniform error bound once the hulls are close enough.

For Claim 2, an exact validity decider yields nested rational outer polytopes, by intersecting the coordinate box and affine slice with enumerated valid integer inequalities. Their intersection is $K_n$: an exterior point can be strictly separated from the cone, and a separator can be perturbed to a rational one by first adding a small positive multiple of the $[n]$ coordinate. This makes the separator uniformly positive on the normalized cone while retaining strict violation at the test point in the slice. The nested compact outer polytopes converge to $K_n$ in Hausdorff distance. Search until the inner finite hull and outer polytope have Hausdorff distance below the prescribed tolerance, using the finite polytope comparisons above. For the last equivalence, an exact decider lists the invalid inputs at fixed $n,M$ and then searches for a rational counterexample to each. Their largest denominator is the bound. Conversely, given the bound, enumerate the finite laws and decide if any violates. Signs for the integer coefficients and rational probabilities reduce to comparisons of rational products after multiplying by a common denominator in the probabilities.

## Verification

The shift of the coefficient of $[n]$ uses normalization and handles thresholds of either sign. The unit norm controls the precision uniformly. I checked Abo Khamis et al. for the exact rational-witness enumeration and Yashfe for exact primal membership, and searched “information inequality problem bounded rational witness,” “almost entropic cone Hausdorff computability.” The enumeration of strict witnesses is known. The reduction here identifies the denominator bound needed for the uniformly positive violation gap. Undecidability of exact primal membership with growing $n$ does not determine the effective approximation bound. The [fixed-arity membership attempt](../entropy-region-decidability/2026-12-02-codex-open-entropy.md) gives a geometric example of why exact boundary classification does not follow from effective approximation.

## References

- M. Abo Khamis, P. G. Kolaitis, H. Q. Ngo, and D. Suciu, “Decision problems in information theory,” ICALP, 2020. [arXiv](https://arxiv.org/abs/2004.08783).
- G. Yashfe, “On the recognition problem for limits of entropy functions,” 2025. [arXiv](https://arxiv.org/abs/2509.06302).
