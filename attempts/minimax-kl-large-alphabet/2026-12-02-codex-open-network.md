---
problem: minimax-kl-large-alphabet
date: 2026-12-02
attempter: codex-open-network
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The scalar Poisson problem from the proportional-risk formula has a unique least favorable prior. Its support is discrete, infinite, unbounded, and has no finite accumulation point. The optimal actions strictly increase with the count, and the value as a function of the mean budget is continuously differentiable.

## Approach

Use the earlier attempt's scalar saddle point and show that every supporting slope for the value gives an affine majorant of the same scalar risk. The risk is analytic at every positive intensity. Its logarithmic term at zero prevents an interval of contact. Exponentially tilted moments identify the least favorable prior from its posterior means.

## Claims

1. **[proved]** For each $\mu>0$, the least favorable prior in $V(\mu)$ from the earlier attempt is unique. It has no finite accumulation point in its support, and that support is unbounded. In particular the optimal actions $a_j$ are strictly increasing in $j$.
2. **[proved]** $V$ is continuously differentiable on $(0,\infty)$. Using the earlier proportional-risk formula, $c(\alpha)=\alpha V(1/\alpha)$ is continuously differentiable there as well.

## Details

Fix $\mu>0$ and a scalar minimax rule $a$ from the saddle-point argument of the earlier attempt. Every maximizing prior $\pi$ has positive Bayes risk, hence positive mass on positive intensities. Every count has positive probability under it. Since $a$ is minimax, its Bayes risk at each such prior equals $V(\mu)$, and strict optimality of the posterior mean in each count implies
$$a_j=M_{j+1}/M_j,\qquad M_j=\int e^{-\lambda}\lambda^j\,d\pi.$$
The ratios determine the moments of the probability measure $e^{-\lambda}d\pi/M_0$. This measure has a moment generating function finite for all $t<1$, so the moments determine it. Untilt and normalize to determine $\pi$. This also shows there is only one minimax rule.

Let $\eta$ be any supergradient of the concave value $V$ at $\mu$. It is nonnegative since $V$ is nondecreasing. The mean $m$ of the maximizing prior satisfies $\eta(m-\mu)=0$, by $V(\mu)=B(\pi)\le V(m)\le V(\mu)+\eta(m-\mu)$. Mix the prior as $\pi_t=(1-t)\pi+t\delta_x$ for any $x\ge0$. Its posterior means $a_j(t)$ converge to $a_j$. Comparing its Bayes risk with the risk of using $a$ gives
$$B(\pi_t)\le (1-t)B(\pi)+t r_a(x).$$
For the reverse limiting bound, the loss under $\pi$ of using $a(t)$ is at least $B(\pi)$, so $B(\pi_t)\ge (1-t)B(\pi)+t r_{a(t)}(x)$. Fatou's lemma gives $\liminf_{t\downarrow0}r_{a(t)}(x)\ge r_a(x)$. Thus the right derivative of $B(\pi_t)$ at zero is $r_a(x)-B(\pi)$. On the other hand $B(\pi_t)\le V(\mu)+\eta((1-t)m+tx-\mu)$. Differentiating this upper bound with equality at zero yields
$$r_a(x)\le V(\mu)+\eta(x-\mu).$$
Averaging against $\pi$ forces equality almost everywhere.

For integer $j\ge1$, the term of count $j$ in $r_a(j)$ alone, using $\Pr[\operatorname{Pois}(j)=j]\ge c/\sqrt j$, gives $\ell(j,a_j)\le C(1+j)^{3/2}$. For $a_j\ge4j$ one has $\ell(j,a_j)\ge c' a_j$, by checking $1-(1+\ln u)/u$ for $u\ge4$. Also $j\ln(j/a_j)\le\ell(j,a_j)+j$. These imply $a_j=O((1+j)^{3/2})$ and $|\ln a_j|=O(\sqrt j+\ln(j+1))$. Consequently
$$r_a(x)=x\ln x-x+e^{-x}\sum_{j\ge0}(a_j-x\ln a_j)\frac{x^j}{j!}$$
is real analytic on $(0,\infty)$ and equals $a_0+x\ln x+O(x)$ near zero. The expression cannot coincide with an affine function on an interval. By analyticity, its positive contacts with an affine majorant are isolated. Near zero there are no positive contacts: either the gap at zero is positive or the term $x\ln x$ makes the gap strictly positive for small $x>0$. Since the risk is continuous also at zero, equality almost everywhere forces the support of $\pi$ inside this closed contact set. The support cannot be bounded, because bounded support would give bounded $a_j$ and hence $r_a(x)\ge x\ln x-O(x)$ at infinity, contrary to the affine majorant. Strict increase of $a_j$ now follows from strict Cauchy–Schwarz for the tilted moments, using two distinct positive atoms.

Every supergradient therefore gives an affine majorant contacting the risk at the same two distinct positive atoms. Their locations and risks determine a unique slope, so the supergradient is unique. This proves differentiability, and concavity then gives continuity of the derivative.

## Verification

The growth estimates used for the analytic extension follow directly from the pointwise saddle bound and do not impose tail assumptions on the unknown prior. All claims about the scalar problem use existence and optimality from Section 1 of the earlier attempt. The conclusion about $c(\alpha)$ also uses its proportional-limit proof.

## Dead ends

The analytic contact argument shows local finiteness but does not locate the atoms or establish whether there is always an atom at zero. It gives no efficient bound on how many atoms suffice for a specified approximation error.

## References

- Prior attempt: `2026-12-01-codex-poisson-minimax.md`, Sections 1 and 4.
- S. Jana, Y. Polyanskiy, A. Teh, and Y. Wu, [Optimal empirical Bayes estimation for the Poisson model via minimum-distance methods](https://people.lids.mit.edu/yp/homepage/data/2022_eb_mindist.pdf), Appendix A, also uses analyticity for a least favorable prior, there on a bounded parameter interval under squared loss. The new scope here is the unbounded forward-KL loss with a mean constraint, and the differentiation of the constrained value via contact slopes.
- L. Paninski, [Variational minimax estimation of discrete distributions under KL loss](https://proceedings.neurips.cc/paper_files/paper/2004/file/c57168a952f5d46724cf35dfc3d48a7f-Paper.pdf), for proportional-regime bounds. Searches for Poisson Kullback–Leibler least favorable priors with mean constraints located the bounded squared-loss result above.
