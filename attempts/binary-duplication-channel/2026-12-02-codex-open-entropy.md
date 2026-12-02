---
problem: binary-duplication-channel
date: 2026-12-02
attempter: codex-open-entropy
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The geometric duplication capacity is continuously differentiable and strictly decreasing on the full interior parameter interval, contingent on the prior optimizer theorem. Its derivative is an average divergence between consecutive run-length posteriors. Individual-prior rates need not be convex, so the capacity's convexity cannot follow from taking a supremum of convex input rates.

## Approach

The negative binomial kernel is a pure birth semigroup when parametrized by logarithmic time. Differentiate mutual information along its forward equation and pass the derivative through the optimization using a compact uniform tail class.

## Claims

1. **[proved]** Using the attainment, uniqueness and tail theorem of [2026-12-02-codex-sync-duplication.md](2026-12-02-codex-sync-duplication.md), the capacity $C(p)$ in nats is $C^1$ on $(0,1)$. If $P_p$ is the optimizer, $Q_p$ its output law, and $\pi_s$ its posterior on $R$ given $S=s$, then
   $$
   C'(p)=-\frac{\sum_{s\ge1}s Q_p(s)D(\pi_s\|\pi_{s+1})}
                      {(1-p)\mathbb E_{P_p} R}<0 .
   $$
2. **[proved]** For the prior giving equal mass to $R=1,3$, the rate is not convex in any right neighborhood of $p=0$.

## Details

For any optimizer of capacity $c$, $D(W_r\|Q_p)\le cr$ for all $r$. Indeed add mass $\eta$ at $r$. The improvement in $I-c\mathbb E R$ is at least $\eta[D(W_r\|Q_{P_\eta})-cr]$, since the old rows contribute their old mutual information plus the nonnegative divergence from the old output to the new one. Lower semicontinuity then implies the inequality. Taking $r=1$ shows $P_p(1)>0$, since otherwise $Q_p(1)=0$ and $W_1(1)>0$. With $q=1-p$, data processing to the event $S=1$ gives
$$
c\ge D(W_1\|Q_p)\ge q\ln(1/P_p(1))+(1-q)\ln(1-q).
$$
Since $c\le\ln2$, all optimizers on an interior compact subinterval satisfy a common bound $P_p(1)\ge\kappa>0$.

The earlier exponential mass bound also gives $P_p(r)\le e^{-c_0 r}$ uniformly with $c_0=C_\Gamma>0$. This and the lower bound at 1 define a compact class in pointwise convergence, with continuous mean cost. On any compact $p$-interval $[a,b]\subset(0,1)$, both $W_p(s\mid r)$ (for $s\ge r$) and $Q_P(s)$ on this prior class have logarithms in absolute value at most $K(1+s)$: drop the binomial coefficient for the row lower bound, and use the $r=1$ contribution to the output. The derivative $|\partial_p W_p|$ is at most $K s W_p$. A positive exponential moment of $S$ is bounded uniformly over the class, because its moment generating function at fixed $R=r$ is the $r$th power of the geometric moment generating function, which is close to one for arguments sufficiently near zero, uniformly for $p\le b$. These bounds justify termwise differentiation, including the entropy cancellations
$$
\partial_p I(P,p)=\sum_{r,s}P(r)\partial_pW_p(s\mid r)
                                      \ln\frac{W_p(s\mid r)}{Q_P(s)}.
$$
They also imply joint continuity in $p,P$ of the rate and its derivative. Truncate at fixed $s$ for the finite sum and use the common exponential bound on the tail. Compactness and uniqueness then imply $P_{p'}\to P_p$ as $p'\to p$. Comparing $C(p')-C(p)$ between the respective fixed-prior rate changes at $P_p$ and $P_{p'}$ gives differentiability and continuity of the derivative by this joint continuity.

Put $t=-\ln(1-p)$. The kernel satisfies $\partial_t W(s\mid r)=(s-1)W(s-1\mid r)-sW(s\mid r)$, as direct differentiation verifies. Substitute in the derivative of information and reindex the birth term. By the same summability,
$$
\partial_t I(P,t)
=\sum_{r,s}sP(r)W(s\mid r)\ln\frac{\pi_{s+1}(r)}{\pi_s(r)}
=-\sum_s sQ_P(s)D(\pi_s\|\pi_{s+1}).
$$
The posterior support only grows, so the displayed divergences are well defined on all contributing entries. The optimizer has a supported $r>1$, since a singleton does not attain positive capacity. Its posterior gains that support point between $s=r-1$ and $s=r$, giving strictly positive divergence at that term. Divide by mean cost and use $dt/dp=1/(1-p)$.

For Claim 2, the event $S=3$ contributes $p^2\ln(1/p)+O(p^2)$ to $H(R\mid S)$: the joint mass at $R=1,S=3$ is $(1-p)p^2/2$, and at $R=3,S=3$ it is $(1-p)^3/2$. Below 3 there is no ambiguity. Above 3 the contribution is $O(p^3\ln(1/p))$, by replacing the actual $S\ge4$ by its occurrence indicator and using $\Pr(R=1,S\ge4)=p^3/2$ and the binary entropy bound. Thus the fixed-prior rate, whose mean cost is 2, has a negative term $-\tfrac12 p^2\ln(1/p)+O(p^2)$ after the constant. Its second difference at $p,2p,3p$ is negative for small enough $p$.

## Verification

I checked the tail and optimizer properties proved in the prior [Gamma-limit attempt](2026-12-02-codex-sync-duplication.md), as well as the [grid experiment](2026-11-28-claude-opus-5-5-convexity-numerics.md) and [certified support experiment](2026-11-30-claude-opus-5-5-certified-bounds.md). Searches for “geometric sticky capacity derivative convexity” and “Yule birth mutual information entropy dissipation” found established Markov entropy contraction and the sticky run-capacity bounds, without the stated differentiable capacity formula. The optimizer regularity step allows support changes. It does not decide the sign of the second derivative or assert that the capacity itself has the nonconvexity of the test prior.

## References

- M. Mitzenmacher, “Capacity bounds for sticky channels,” *IEEE Trans. Inf. Theory*, 2008. [Author copy](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2008a.pdf).
- M. Cheraghchi and J. Ribeiro, “Sharp analytical capacity upper bounds for sticky and related channels.” [arXiv](https://arxiv.org/abs/1806.06218).
