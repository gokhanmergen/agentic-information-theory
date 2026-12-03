---
problem: courtade-kumar-qary
date: 2026-11-30
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claims

1. **[proved]** Let $P_A$ be uniform on a nonempty subset of $[7]^2$,
   let $U_2$ be uniform on the grid, and let $W$ be the seven-symbol
   symmetric channel. For every $0<\alpha<6/7$,
   $D(P_AW^{\otimes2}\Vert U_2)\le
   [C_7(\rho)/\ln7]D(P_A\Vert U_2)$, where
   $\rho=1-7\alpha/6$ and $C_7(\rho)$ is the one-coordinate information.
2. **[proved]** For seven-symbol inputs with $1\le n\le5$ uniform
   independent coordinates, a deterministic quantizer using at most six
   labels is strictly below the coordinate benchmark at every
   $0<\alpha<6/7$.
3. **[proved]** For three input coordinates, the same strict comparison
   holds at every output entropy at most $233/125$ nats. Any output
   law above that ceiling, on at most seven labels, has seven positive
   fiber sizes, each between $9$ and $103$ inclusive.

## Flat two-coordinate laws

Use natural logarithms. The [six-symbol argument](2026-11-30-m7mdd77-six-symbol-flat-pair.md)
compresses rows and columns by majorization. The same argument applies
with seven symbols. For a size-$k$ downset, let $d_y$ be the row-plus-column
count at $y$, and $z_y$ its membership indicator. Its likelihood ratio is
$$
v_y=(1-\rho)^2+(7d_y/k)\rho(1-\rho)+(49z_y/k)\rho^2.
$$
The target upper bound on $\mathbb E(v_Y\ln v_Y)$ is $tC_7(\rho)$
with uniform $Y$ and $t=\ln(49/k)/\ln7$. Points, full rows or columns,
and the full grid yield equality by the product formulas. The
checker compares the other 3,427 nonempty downsets.

Let $M$ denote the sum of squared row and column counts. The squared
norm of the degree-one input component is $(7M-2k^2)/k^2$. The
checker bounds it strictly by $(23/4)t$. The full variance is
$7^t-1\le24t$ on $0\le t\le2$. The noise eigenvalues
$\rho,\rho^2$ give an output variance upper bound of
$t\rho^2(23+73\rho^2)/4$. Using $v_y\ge1-2\rho$ and
the second derivative of $v\ln v$ bounds the divergence above
by that variance divided by $2(1-2\rho)$. The coordinate lower
bound is $6\rho^2/[2(1+6\rho)]$. The comparison holds for
$0<\rho\le2^{-8}$ because the checker verifies
$6(1-2\rho)>(1+6\rho)(23+73\rho^2)/4$ at $2^{-8}$.

For low noise, put $u_y=k(P_AW^{\otimes2})(y)$ and let $E$
be the mass outside $A$. The outward directed boundary is
$14k-M$. The checker verifies $(14k-M)/(6k)>(1081/1000)t$,
so the single-error terms give
$E>(1081/1000)t\alpha(1-\alpha)$. For $y\notin A$ one has
$u_y\le2\alpha$, and for $y\in A$ one has $u_y\ge(1-\alpha)^2$.
Using $-\ln u\ge1-u$ in the sum on $A$ yields entropy increase
at least $E[\ln(1/\alpha)-\ln2+(1-\alpha)^2]$. On
$0<\alpha\le2^{-46}$ this exceeds
$$
\frac{27}{25}\,t\alpha[\ln(1/\alpha)+299/1000].
$$
The constants follow from $1-\alpha\ge(27/25)/(1081/1000)$,
$(1-\alpha)^2\ge999/1000$, and $\ln2<7/10$. The displayed
bound is greater than $t\alpha[\ln(1/\alpha)+1+\ln6]$
using $\ln2>11/16$ and $1+\ln6<14/5$. The latter bounds the
scaled coordinate loss from $\ln7$, settling the comparison.

The [verifier](code/verify_seven_symbol_flat_pair.py) uses the
six-symbol dyadic midpoint and derivative comparisons on
$[2^{-8},1-2^{-46}]$ in $\rho$. It accepts 114 intervals at
depth at most 45. The endpoint estimates overlap this range.

## Quantizer bounds

Put $c=1721/1000$ and $r=C_7(\rho)/\ln7$. The
[scalar verifier](code/verify_small_output_contraction.py)
checks that the uniform-reference KL contraction coefficient
$\eta$ has $r\le\eta<C_7(\rho)/c$, with the lower inequality
also following by testing a point mass.

For a uniform law $P_A$ on a fiber, use the conditional-pair
argument in the six-symbol proof. Put a uniformly chosen pair
last in the chain rule, upper-bound the contributions of
the first $n-2$ coordinates by $\eta$, and use claim 1 on the
conditional uniform subsets in the last pair. The average
input divergence in the last pair is at least
$2D(P_A\Vert U_n)/n$ by the entropy chain rule. Thus the
coefficient for the fiber is at most
$[(n-2)\eta+2r]/n$. Averaging multiplies this coefficient by
the quantizer's output entropy. The verifier checks
$$
\frac{233}{375}\left(\frac1c+\frac2{\ln7}\right)<1,
\qquad
\frac{\ln6}{5}\left(\frac3c+\frac2{\ln7}\right)<1.
$$
They give the three-coordinate ceiling and the up-to-five-coordinate
claim, respectively. For $n=1$ a quantizer using fewer than
seven labels merges symbols whose noisy conditional laws differ,
so data processing is strict.

If an output atom has probability $k/343$, entropy is at most
$$
-\frac{k}{343}\ln\frac{k}{343}
-\left(1-\frac{k}{343}\right)\ln\frac{1-k/343}{6}
$$
by equalizing the other six probabilities. The exact interval
check places this upper bound below the ceiling for every
positive $k<343$ outside $9,\ldots,103$. A constant label has
entropy zero, and a law using at most six labels has entropy
at most $\ln6$. This proves the size restriction in claim 3.

Run with assertions enabled.

    python3 attempts/courtade-kumar-qary/code/verify_seven_symbol_flat_pair.py

## Scope

The scalar ceiling $c$ is below $\ln6$. Applying it without the
conditional pair cannot certify the six-label comparison. This
extends the catalog's six-symbol conditional-pair proof. The original
[Courtade–Kumar paper](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf)
and [Formal Conjectures entry](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Paper/CourtadeKumar/)
use binary inputs.
