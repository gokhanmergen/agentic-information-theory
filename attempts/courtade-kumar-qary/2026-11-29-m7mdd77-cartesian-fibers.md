---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claims

1. **[proved]** The q-ary Courtade–Kumar inequality holds at every
   admissible noise value in every dimension if every nonempty fiber of
   the quantizer is a Cartesian product of coordinate subsets. The only
   equality cases are permuted coordinate projections.
2. **[proved]** With $m$ nonempty Cartesian fibers, the mutual information
   in nats is at most $K_\rho(\ln m)$, where $K_\rho$ is defined below.
   Equality holds precisely when the partition splits a single coordinate
   into $m$ equally sized classes. In particular, the bound is attained
   if and only if $m$ divides $q$.

## One-coordinate divergence

Let $q\ge2$, $n\ge1$, and $0<\rho<1$, where the crossover probability is
$\alpha=(1-\rho)(q-1)/q$. A channel use is the mixture of retaining
the input with probability $\rho$ and replacing it with a uniform symbol
with probability $a=1-\rho$. Write $U_q$ for the uniform law.

Conditional on a Cartesian fiber $A=\prod_i A_i$, the coordinates of
the uniform input are independent. Set $t_i=|A_i|/q$. The output law
in coordinate $i$ has density relative to $U_q$ equal to $a+\rho/t_i$
on $A_i$ and $a$ outside $A_i$. Hence the divergence in this coordinate,
at an arbitrary subset proportion $t\in(0,1]$, is
$$
D(t)=t(a+\rho/t)\ln(a+\rho/t)+(1-t)a\ln a
=\ln a+(\rho+at)\ln\left(1+\frac{\rho}{at}\right).
$$
It depends only on the proportion. By additivity of relative entropy
for independent coordinates,
$$
D(P_{Y\mid X\in A}\Vert U_q^{\otimes n})=\sum_i D(t_i).
$$

## Combining the restricted coordinates

Put $K_\rho(s)=D(e^{-s})$ for $s\ge0$ and let $x=\rho e^s/a$.
Then $K_\rho(0)=0$ and
$$
K_\rho'(s)=\rho\left(1-\frac{\ln(1+x)}x\right),\qquad
K_\rho''(s)=\rho\left(\frac{\ln(1+x)}x-\frac{1}{1+x}\right)>0 .
$$
The sign follows by integrating $1/(1+t)$ from $0$ to $x>0$.
Strict convexity and the value at zero give
$K_\rho(s)+K_\rho(t)\le K_\rho(s+t)$, with equality exactly
when one of $s,t$ is zero. For example, for $s,t>0$,
$K_\rho(s+t)-K_\rho(s)=\int_0^t K_\rho'(s+u)\,du >
\int_0^t K_\rho'(u)\,du=K_\rho(t)$.
Thus if the fiber has probability $p=\prod_i t_i$, its contribution to
mutual information is at most
$$
p\sum_i K_\rho(-\ln t_i)\le p K_\rho(-\ln p)=:G_\rho(p).
$$
Equality at this step holds exactly when the fiber restricts at most
one coordinate.

## Combining the fibers

For $p>0$, writing $c=\rho/a$ gives
$$
G_\rho(p)=p\ln a+a p(p+c)\ln(1+c/p),\qquad
G_\rho''(p)=a\left(2\ln(1+x)-\frac{x(2+x)}{1+x}\right),\quad x=c/p.
$$
The parentheses vanish at $x=0$ and have derivative
$-x^2/(1+x)^2$, so $G_\rho$ is strictly concave. Since $Y$ is
uniform, the conditional divergences from the first section sum,
weighted by the fiber probabilities $p_1,\ldots,p_m$, to $I(f(X);Y)$.
Jensen's inequality therefore gives
$$
I(f(X);Y)\le\sum_{j=1}^m G_\rho(p_j)
 \le mG_\rho(1/m)=K_\rho(\ln m).
$$
Equality in the second inequality requires probabilities $1/m$. When
$m>1$, each equality fiber restricts exactly one coordinate. Two
such fibers that restrict different coordinates intersect, since the
coordinate restrictions are on nonempty, independent factors.
Disjointness forces every fiber to restrict the same coordinate,
and then the allowed subsets must each have cardinality $q/m$.
Conversely, that single-coordinate partition attains the formula
whenever $m$ divides $q$. For $m=1$ the unique partition is the full
grid and the bound is zero.

Finally $K_\rho$ is strictly increasing, since $\ln(1+x)<x$.
For the catalog's output size at most $q$, the upper bound is
$K_\rho(\ln q)=D(1/q)$ in nats. A singleton restriction in one
coordinate produces the usual one-use channel row, so this is
$\ln q-h_{\rm nat}(\alpha)-\alpha\ln(q-1)$. Division by $\ln2$
gives the stated bit bound. Equality is possible only for $m=q$,
when the equally sized classes are singletons.

## Related work

The original [binary paper](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf)
and the [multibit paper](https://arxiv.org/abs/2609.26444) address
binary symmetric channels. The above argument uses exact
conditional product laws. The conclusion covers all such q-ary
quantizers in the admissible noise interval.
