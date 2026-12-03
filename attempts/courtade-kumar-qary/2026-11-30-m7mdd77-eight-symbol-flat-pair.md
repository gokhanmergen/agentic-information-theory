---
problem: courtade-kumar-qary
date: 2026-11-30
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claims

1. **[proved]** Let $P_A$ be uniform on a nonempty subset of $[8]^2$
   and let $U_2$ be uniform on the grid. For the eight-symbol symmetric
   channel $W$ at $0<\alpha<7/8$, with retention $\rho=1-8\alpha/7$
   and one-coordinate information $C_8(\rho)$,
   $D(P_AW^{\otimes2}\Vert U_2)\le
   [C_8(\rho)/\ln 8]D(P_A\Vert U_2)$.
2. **[proved]** For $1\le n\le4$ independent uniform eight-symbol
   input coordinates, a deterministic quantizer with at most seven
   output labels is strictly suboptimal throughout that noise range.
3. **[proved]** For $n=3$, the strict comparison holds at every output
   entropy at most $1997/1000$ nats. An output law with at most eight
   labels above that ceiling has eight positive fiber sizes, each in
   $9,\ldots,141$.

## Flat laws on two coordinates

Use the grid compression from the
[six-symbol proof](2026-11-30-m7mdd77-six-symbol-flat-pair.md).
It is enough to compare downsets. Write $k=|A|$ and
$t=\ln(64/k)/\ln 8$. Points, full rows or columns, and the full grid
give equality by the product formulas. There are 12,865 other nonempty
downsets.

Let $M$ be the sum of squared row and column counts. The verifier
bounds the degree-one squared norm $(8M-2k^2)/k^2$ strictly by
$(27/4)t$. The full variance is $8^t-1\le(63/2)t$, so the
noisy likelihood ratio has variance at most
$t\rho^2(27+99\rho^2)/4$. Taylor's bound using a likelihood ratio at
least $1-2\rho$ gives a divergence of at most this variance divided by
$2(1-2\rho)$. The coordinate divergence is at least
$7\rho^2/[2(1+7\rho)]$. The desired comparison follows on
$0<\rho\le2^{-8}$ from the rational inequality
$7(1-2\rho)>(1+7\rho)(27+99\rho^2)/4$ at $\rho=2^{-8}$.

For low noise, the directed outward boundary is $16k-M$.
The verifier bounds $(16k-M)/(7k)$ below by $(1073/1000)t$.
The one-error terms then put mass at least
$(1073/1000)t\alpha(1-\alpha)$ outside $A$. There the noisy
probabilities multiplied by $k$ are at most $2\alpha$, while
inside they are at least $(1-\alpha)^2$. As in the six-symbol proof,
$-\ln u\ge1-u$ on the inside gives an entropy increase at least
$$
(1073/1000)t\alpha(1-\alpha)
[\ln(1/\alpha)-\ln 2+(1-\alpha)^2].
$$
On $0<\alpha\le2^{-56}$ this exceeds
$t\alpha[\ln(1/\alpha)+1+\ln 7]$, an upper bound on the scaled
one-coordinate information loss. The numerical comparisons follow from
$1-\alpha\ge1072/1073$, $(1-\alpha)^2\ge999/1000$,
$11/16<\ln 2<7/10$, and $1+\ln 7<3$.

The midpoint and derivative interval calculation covers
$[2^{-8},1-2^{-56}]$ in $\rho$. It accepts 127 intervals at
depth at most 55. Both analytic endpoint estimates meet this range.

## Quantizers

The scalar calculation gives a uniform-reference contraction
coefficient strictly below $C_8(
ho)/(1851/1000)$. With
$r=C_8(\rho)/\ln 8$, the
[conditional-pair argument](2026-11-30-m7mdd77-seven-symbol-flat-pair.md)
bounds the coefficient for a uniform $n$-coordinate fiber by
$[(n-2)\eta+2r]/n$ when $n\ge2$. This bound is nondecreasing in $n$
since $\eta\ge r$. Multiplying by quantizer entropy gives claims 2
and 3 using the checked rational inequalities
$$
\frac{1997}{3000}\left(\frac{1000}{1851}+\frac2{\ln 8}\right)<1,
\qquad
\frac{\ln 7}{4}\left(\frac{2000}{1851}+\frac2{\ln 8}\right)<1.
$$
For $n=1$, merging input symbols with different noisy conditional laws
gives strict data processing. For $n=3$, the maximum entropy compatible
with an atom of mass $k/512$ is attained by making the other seven
masses equal. The verifier checks that this entropy is at most the
ceiling for every positive size outside $9,\ldots,141$. A constant
output has entropy zero.

Run with assertions enabled.

    python3 attempts/courtade-kumar-qary/code/verify_eight_symbol_flat_pair.py
