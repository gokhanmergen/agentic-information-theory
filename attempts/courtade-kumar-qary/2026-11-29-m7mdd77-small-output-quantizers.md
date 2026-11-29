---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claims

1. **[proved]** For any input length with the uniform input and the
   memoryless q-ary symmetric channel, let $Z$ be a quantizer with
   $m$ used output labels. In nats,
   $$ I(Z;Y)\le\min\{\rho I(Z;X),\,\ln(1+(m-1)\rho^2)\}, $$
   where $\rho=1-q\alpha/(q-1)$ and $0<\rho<1$. This also holds
   for randomized quantizers with $Z-X-Y$ a Markov chain.
2. **[proved]** At every admissible noise value, a quantizer with $m$
   used labels is strictly worse than a coordinate projection if
   $q-1\ge6m(m-1)$. For $m=2,3,4$, the respective sufficient thresholds
   improve to $q\ge4,7,16$.

## Contraction in relative entropy

Write $U$ for the uniform measure on the entire input grid. Conditional
on the coordinates $S$ that are retained, the output of the channel
with any input law $P$ is $P_S\otimes U_{S^c}$. Every coordinate is in
$S$ independently with probability $\rho$. Convexity of relative
entropy in its first argument gives
$$
D(T_\rho P\Vert U)\le \mathbb E_S D(P_S\Vert U_S)
=\rho n\ln q-\mathbb E_S H(P_S).
$$
In the entropy chain rule on $S$, the term at $i\in S$ conditions only on
the earlier coordinates in $S$. Conditioning on all earlier coordinates
can only reduce entropy. Taking expectations in that chain rule gives
$\mathbb E_S H(P_S)\ge\rho H(P)$. Thus
$D(T_\rho P\Vert U)\le\rho D(P\Vert U)$.
Apply this inequality to each conditional law $P_{X\mid Z=z}$ and
average over $z$. Since $X$ and $Y$ are both uniform, this gives
$I(Z;Y)\le\rho I(Z;X)\le\rho H(Z)$.

## Contraction in chi-square divergence

For $p_z=\Pr(Z=z)>0$ put $g_z(x)=\Pr(Z=z\mid X=x)$. The channel is
symmetric, so the output conditional on $Z=z$ has density
$T_\rho g_z/p_z$ relative to the uniform measure. Each coordinate
averaging operator is an orthogonal projection on functions under
that measure. Decomposing into the products of the constant and
mean-zero coordinate spaces, $T_\rho$ multiplies a component of
degree $j$ by $\rho^j$. Hence
$$
\chi^2(P_{ZY}\Vert P_ZP_Y)
=\sum_z \frac{\operatorname{Var}(T_\rho g_z)}{p_z}
\le\rho^2\sum_z\frac{\operatorname{Var}(g_z)}{p_z}
\le\rho^2(m-1).
$$
The last step uses $0\le g_z\le1$ and $\mathbb E[g_z]=p_z$.
For probability measures $P\ll Q$, Jensen's inequality under $P$
gives $D(P\Vert Q)\le \ln(1+\chi^2(P\Vert Q))$. This yields the
other bound in Claim 1.

## Comparing the bounds with one coordinate

For $x=\rho$ and $a=q-1$, the mutual information of a copied coordinate is
$$
C_q(x)=\frac{1+ax}{q}\ln(1+ax)
       +\frac{a(1-x)}q\ln(1-x).
$$
It has $C_q(0)=C_q'(0)=0$ and
$$
C_q''(x)=\frac{a}{(1-x)(1+ax)}
\ge \frac{a}{1+ax}.
$$
The case $m=1$ is immediate. For $m\ge2$ put $r=m-1$. When
$a\ge6mr$, define $x_0=1/(2r)-1/a\in(0,1)$.
For $0<x\le x_0$, the lower bound on curvature is at least $2r$,
so $C_q(x)\ge r x^2>\ln(1+r x^2)$. For $x\ge x_0$, integrate
the curvature lower bound twice to get
$$
C_q(x)\ge (x+1/a)\ln(1+ax)-x
> x\bigl(\ln(1+ax)-1\bigr)>x\ln m .
$$
The last inequality uses $1+ax\ge a/(2r)\ge 3m$ and $\ln 3>1$.
Either range strictly exceeds the corresponding upper bound from Claim 1.

For the three smaller cases, a comparison with $L_r(x)=\ln(1+r x^2)$
alone suffices. Multiplying $C_q''(x)-L_r''(x)$ by the positive
denominator $(1-x)(1+ax)(1+r x^2)^2$ gives
$$
(a-2r)-2r(a-1)x+(4ar+2r^2)x^2
 +r^2 x^3\bigl(2(a-1)-ax\bigr).
$$
The last term is nonnegative for $a\ge2$ and $0\le x\le1$. For
$(r,a)=(1,3),(2,6),(3,15)$, the minimum of the preceding
quadratic over all real $x$ is $5/7,3/14,1/11$, respectively.
Integrating twice gives the stated strict comparisons at
$q=4,7,16$. They hold for all larger $q$, since for fixed $x\in(0,1)$
the expression
$$ C_q(x)=\ln(1-x)+\bigl(x+(1-x)/q\bigr)\ln(1+xq/(1-x)) $$
is increasing in $q$. Its derivative has the sign of
$t-\ln(1+t)>0$ at $t=xq/(1-x)$.

The comparison is with the catalog expression in nats. Dividing
both sides by $\ln 2$ gives the result in bits.

## Related work

The [original Courtade–Kumar paper](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf)
states the binary problem. [Makur and Polyanskiy](https://arxiv.org/abs/1609.06877)
use chi-square divergence to study comparison of symmetric channels.
The proof above uses the exact spectrum of uniform coordinate
resampling and a direct entropy chain-rule bound.
