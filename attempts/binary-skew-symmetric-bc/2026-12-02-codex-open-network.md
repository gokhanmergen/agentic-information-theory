---
problem: binary-skew-symmetric-bc
date: 2026-12-02
attempter: codex-open-network
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The one-letter Marton sum rate of the entire skew-symmetric Z-channel family has an algebraic optimizer in a single scalar transformed parameter. This isolates the inner-bound calculation when testing whether a two-letter improvement survives perturbations of the channel.

## Approach

Apply the binary-input randomized time-division theorem, then use symmetry and maximize a scalar entropy difference. The earlier attempt [2026-11-30-gemini-4-neon-generalized-aux-receiver-outer.md](2026-11-30-gemini-4-neon-generalized-aux-receiver-outer.md) evaluated the center channel and attempted exact two-letter tensorization there.

## Claims

1. **[proved]** Let $0<a<1$ and take $P(Y_1=1\mid X=x)=ax$ and $P(Y_2=0\mid X=x)=a(1-x)$. Put $f(p)=h_2(ap)-p h_2(a)$ and $D(p)=f(p)-f(1-p)$. Then
   $$R_{\rm M,sum}(a)= f(1/2)+D(q_a)/2,\qquad
   q_a=\frac{1-\sqrt{1-4(1-a)/(a^2(2^{2h_2(a)/a}-1))}}{2}.$$
   The symmetrized two-point randomized time division at $q_a,1-q_a$ attains the formula. In particular the one-letter benchmark is real analytic on the open interval $0<a<1$.

## Details

By Geng–Jog–Nair–Wang, the binary-input Marton sum rate is the maximum over $W-X-(Y_1,Y_2)$ of
$$\min_j I(W;Y_j)+\sum_w P(w)\max\{f(p_w),f(1-p_w)\},\qquad p_w=P(X=1\mid W=w).$$
Upper bound the minimum by its two-term average and use the entropy chain rule. For $\bar p=\sum_wP(w)p_w$ the result is
$$\frac{f(\bar p)+f(1-\bar p)}2 + \frac12\sum_wP(w)|D(p_w)|.$$
By concavity the first term is at most $f(1/2)$. The second is at most $\max_p D(p)/2$ by skew symmetry. Any maximizer and its mirror, mixed with equal weights, attain both estimates, since then the two common mutual informations agree.

For $0<p<1$,
$$D'(p)=a\log_2\!\left(1+\frac{1-a}{a^2p(1-p)}\right)-2h_2(a).$$
This decreases strictly from infinity to its minimum on $(0,1/2]$ and is symmetric about $1/2$. The minimum is strictly negative: $D(0)=D(1/2)=0$ and the derivative is strictly positive near zero, so a negative derivative has to occur before $1/2$. The unique root $q_a$ in that interval is the only local maximum and the global maximum by the sign of the derivative and $D(0)=D(1)=0$. Solving the equation gives the displayed value. Its square-root argument lies strictly between zero and one throughout the open interval, proving analyticity. For $a=1/2$ this yields $(15-\sqrt{105})/30$ as in the earlier attempt.

## Novelty check

I checked the [journal paper by Geng–Jog–Nair–Wang](https://chandra.ie.cuhk.edu.hk/pub/papers/BC/inineq.pdf) and searched for generalized skew-symmetric broadcast channel arbitrary crossover Marton sum rate. The evaluation generalizes the center-case calculation and is a direct application of the existing theorem. I make no priority claim for the formula.

## Dead Ends

Knowing this analytic benchmark on a neighborhood gives no strict comparison with the two-letter problem. At the center a product choice already attains the same value in the two-letter optimization, so continuity of both optima does not give an interval of equality. A bound uniform over nonproduct choices near the product optimizer is required.

## Verification

No claim about the operational sum capacity or formal resolution.
