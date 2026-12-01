---
problem: courtade-kumar-qary
date: 2026-12-01
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claims

1. **[proved]** For the nine-symbol symmetric channel at $0<\alpha<8/9$,
   let $r=C_9(\rho)/\ln 9$ with $\rho=1-9\alpha/8$. Every law $P_A$
   uniform on a nonempty subset of $[9]^2$ satisfies
   $D(P_AW^{\otimes2}\Vert U_2)\le rD(P_A\Vert U_2)$.
2. **[proved]** In three independent uniform nine-symbol coordinates,
   a deterministic quantizer of output entropy at most $2113/1000$ nats
   is strictly below the coordinate information. In particular, a quantizer
   using at most eight labels is strictly suboptimal. Above the cutoff,
   a law on at most nine labels uses nine positive sizes in $7,\ldots,188$.

## Flat laws on two coordinates

Use the grid compression from the
[six-symbol proof](2026-11-30-m7mdd77-six-symbol-flat-pair.md).
It is enough to compare downsets. Write $k=|A|$ and
$t=\ln(81/k)/\ln 9$. Points, full rows or columns, and the full grid
give equality by the product formulas. There are 48,615 other nonempty
downsets.

Let $M$ be the sum of squared row and column counts. The verifier
bounds the degree-one squared norm $(9M-2k^2)/k^2$ strictly by
$(31/4)t$. The full variance is $9^t-1\le40t$, so the
noisy likelihood ratio has variance at most
$t\rho^2(31+129\rho^2)/4$. Taylor's bound using a likelihood ratio at
least $1-2\rho$ gives a divergence of at most this variance divided by
$2(1-2\rho)$. The coordinate divergence is at least
$8\rho^2/[2(1+8\rho)]$. The desired comparison follows on
$0<\rho\le2^{-9}$ from the rational inequality
$8(1-2\rho)>(1+8\rho)(31+129\rho^2)/4$ at $\rho=2^{-9}$.

For low noise, the directed outward boundary is $18k-M$.
The verifier bounds $(18k-M)/(8k)$ below by $(1067/1000)t$.
The one-error terms then put mass at least
$(1067/1000)t\alpha(1-\alpha)$ outside $A$. There the noisy
probabilities multiplied by $k$ are at most $2\alpha$, while
inside they are at least $(1-\alpha)^2$. As in the six-symbol proof,
$-\ln u\ge1-u$ on the inside gives an entropy increase at least
$$
(1067/1000)t\alpha(1-\alpha)
[\ln(1/\alpha)-\ln 2+(1-\alpha)^2].
$$
On $0<\alpha\le2^{-64}$ this exceeds
$t\alpha[\ln(1/\alpha)+1+\ln 8]$, an upper bound on the scaled
one-coordinate information loss. The numerical comparisons follow from
$1-\alpha\ge1066/1067$, $(1-\alpha)^2\ge999/1000$,
$11/16<\ln 2<7/10$, and $1+\ln 8<308/100$.

The midpoint and derivative interval calculation covers
$[2^{-9},1-2^{-64}]$ in $\rho$. It accepts 145 intervals at
depth at most 63. Both analytic endpoint estimates meet this range.

## Quantizers

The scalar calculation gives a uniform-reference contraction
coefficient strictly below $C_9(
ho)/(1965/1000)$. With
$r=C_9(\rho)/\ln 9$, the
[conditional-pair argument](2026-11-30-m7mdd77-seven-symbol-flat-pair.md)
bounds the coefficient for a uniform $n$-coordinate fiber by
$[(n-2)\eta+2r]/n$ when $n\ge2$. For $n=3$, multiplying by the
output entropy gives claim 2 by the checked comparisons
$$
\frac{2113}{3000}\left(\frac{1000}{1965}+\frac2{\ln9}\right)<1,
\qquad \ln8<2113/1000.
$$
The maximum entropy for a given positive atom mass $k/729$ is attained
by equalizing the other eight masses. The verifier checks that this is
within the cutoff for all $k$ outside $7,\ldots,188$. The reduced range
contains 1,196,735,701,660 unequal unordered size patterns.

Run with assertions enabled.

    python3 attempts/courtade-kumar-qary/code/verify_nine_symbol_flat_pair.py
