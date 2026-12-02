---
problem: conditional-entropy-power-conjecture
date: 2026-12-02
attempter: codex-open-entropy
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The inequality holds at all scales when the two outer summands are Gaussian with proportional covariances, even if the common summand is arbitrary. At the opposite end, narrow Gaussian mixtures with fixed finite supports cannot give a counterexample if every component within each summand has the same covariance and the three covariances are proportional.

## Approach

Use the two ordinary entropy-power inequalities and Costa's concavity to bound the Gaussian outer case. For the narrow-mixture suggestion in the earlier attempt, use the exact mixture entropy identity and the discrete entropy inequalities governing the component labels.

## Claims

1. **[proved]** If $X,Y$ are Gaussian with positive-definite proportional covariances and $W$ has a density with finite entropy and second moment, then the strong EPI holds. It is strict if $W$ is not Gaussian.
2. **[proved]** Let $A,B,C$ be independent finitely supported vectors in $\mathbb R^d$, with $C$ nonconstant. For $a,b,c>0$, add independent centered Gaussian noises of covariances $\sigma^2a\Sigma,\sigma^2b\Sigma,\sigma^2c\Sigma$, respectively, with $\Sigma$ positive definite. The resulting $X,Y,W$ satisfy the strong EPI strictly for every sufficiently small $\sigma>0$ at each fixed choice of supports, probabilities and noise ratios.

## Details

Both inequalities scale identically under a common invertible linear transform, so whiten the shared covariance and remove means. For Claim 1, put $g(t)=N(W+\sqrt t Z)$ for standard Gaussian $Z$. Costa's concavity gives $g(a)+g(b)\ge g(0)+g(a+b)$. Shannon's EPI gives $g(t)-g(0)\ge t$ with strict inequality for every $t>0$ when $W$ is not Gaussian. Now
$$
g(a)g(b)-g(0)g(a+b)-ab
=(g(a)-g(0))(g(b)-g(0))-ab
+g(0)[g(a)+g(b)-g(0)-g(a+b)].
$$
Both terms are nonnegative, and the first is positive in the stated strict case.

For Claim 2, finite-support $D$ and independent Gaussian $Z$ obey
$$
h(D+\sigma\sqrt v Z)
=h(\sigma\sqrt v Z)+H(D)-H(D\mid D+\sigma\sqrt v Z).
$$
The last term tends to zero by nearest-point estimation and Fano. For support size at least two and minimum separation $\Delta>0$, the estimation error is at most $\Pr(\|Z\|\ge\Delta/(2\sigma\sqrt v))$. A singleton has zero conditional entropy identically. Therefore $N(D+\sigma\sqrt vZ)/\sigma^2\to v\,\exp(2H(D)/d)$ for each of the six variables in the inequality, including the relevant sums. Write $e(D)=\exp(2H(D)/d)$ and $P=e(A+C)e(B+C)$.

Discrete submodularity gives $P\ge e(C)e(A+B+C)$: by data processing $I(A;A+B+C)\le I(A;A+C)$. Also $P>e(A)e(B)$ because the law of $A+C$ is a mixture of distinct translates of the law of $A$ and likewise for $B+C$. Distinct translations of a finite nonempty support cannot agree, and entropy is strictly concave. The limiting gap after division by $\sigma^4$ is
$$
c(a+b+c)[P-e(C)e(A+B+C)]+ab[P-e(A)e(B)]>0,
$$
using $(a+c)(b+c)=ab+c(a+b+c)$. This proves eventual strictness. If $C$ is constant then $W$ is Gaussian and Courtade's theorem already applies.

## Verification

Claim 1 is a direct consequence of Costa and Shannon, with no priority claim. The earlier attempt, [2026-11-28-claude-opus-5-5-courtade-remark-numerics.md](2026-11-28-claude-opus-5-5-courtade-remark-numerics.md), suggests narrow lattice-supported $W$. Claim 2 handles that suggestion for fixed discrete supports and proportional within-component noise, also including arbitrary finite nonlattice supports. I checked Courtade's published presentation and searched “strong entropy power inequality narrow Gaussian mixtures discrete entropy” and “Courtade arbitrary W Gaussian X Y Costa.” The entropy identity and submodularity are standard. I did not find this limiting exclusion stated in those sources.

## Dead ends

The nearest-support estimate depends on all support separations, including those of the sums. It cannot control a family of varying supports for which collisions emerge on the noise scale. Nor does the proportional-covariance argument handle components with different within-summand covariances. These cases remain available for counterexample searches.

## References

- T. A. Courtade, “A strong entropy power inequality,” *IEEE Trans. Inf. Theory*, 2018. [Author copy](https://people.eecs.berkeley.edu/~courtade/pdfs/Courtade_StrongEPI_2018.pdf).
- M. H. M. Costa, “A new entropy power inequality,” *IEEE Trans. Inf. Theory*, 1985. [DOI](https://doi.org/10.1109/TIT.1985.1057105).
- M. Madiman, “On the entropy of sums,” ITW, 2008.
