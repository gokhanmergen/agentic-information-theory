---
problem: courtade-kumar-qary
date: 2026-12-01
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claims

1. **[proved]** Let $P_A$ be uniform on a nonempty subset of $[10]^2$.
   For the ten-symbol symmetric channel at $0<\alpha<9/10$ and
   $\rho=1-10\alpha/9$, with $U_2$ uniform on the grid,
   $D(P_AW^{\otimes2}\Vert U_2)\le
   [C_{10}(\rho)/\ln 10]D(P_A\Vert U_2)$.
2. **[proved]** In three independent uniform ten-symbol coordinates,
   a deterministic quantizer of output entropy at most $2218/1000$ nats
   has strictly less information than a coordinate throughout the
   admissible noise range. This includes quantizers using at most nine
   labels. A law on at most ten labels above the cutoff uses all ten
   labels, with positive fiber sizes from 6 through 242.

## Flat pairs

Use the [nine-symbol comparison](2026-12-01-m7mdd77-nine-symbol-flat-pair.md)
with $q=10$. Grid compression reduces to downsets, and points, full
rows or columns, and the full grid satisfy the bound directly.
Write $k=|A|$, $t=\ln(100/k)/\ln10$, and let $M$ be the sum of
squared row and column sizes. For the other 184,751 nonempty
shapes, the verifier bounds the degree-one squared norm
$(10M-2k^2)/k^2$ above by $(35/4)t$. The full variance satisfies
$10^t-1\le(99/2)t$. Using the retention eigenvalues $\rho,\rho^2$
and the likelihood ratio lower bound $1-2\rho$ bounds the
divergence by $t\rho^2(35+163\rho^2)/[8(1-2\rho)]$.
The coordinate comparison follows for $0<\rho\le2^{-9}$
from $9(1-2\rho)>(1+9\rho)(35+163\rho^2)/4$ at the right
endpoint.

For low noise, let $u_y=k(P_AW^{\otimes2})(y)$ and let $d_y$
be the row-plus-column count at $y$. On $y\notin A$, set
$w_y=d_y/9$. Then $\alpha(1-\alpha)w_y\le u_y\le2\alpha$.
On $y\in A$ one has $u_y\ge(1-\alpha)^2$, and the sum of
$1-u_y$ over $A$ equals the sum of $u_y$ outside $A$. Put
$\lambda=k^{-1}\sum_{y\notin A}w_y$ and
$B=k^{-1}\sum_{y\notin A} w_y\ln w_y$ with zero terms omitted.
Monotonicity of $-u\ln u$ for $u\le2\alpha$ at low noise,
and $-\ln u\ge1-u$ on $A$, give an entropy increase at least
$$
\alpha[(1-\alpha)\lambda\ln(1/\alpha)
       +(1-\alpha)^3\lambda-(1-\alpha)B].
$$
For $p=1-2^{-64}$ the verifier checks $p\lambda>t$ and
$$
(p\lambda-t)64\ln2+p^3\lambda-\max(B^+,pB^+)
>t(1+\ln9)
$$
where $B^+$ is an upper enclosure of $B$. This proves the
strict comparison at $0<\alpha\le2^{-64}$.

## Interval certificate

On $[2^{-9},1-2^{-64}]$ in $\rho$, group the downsets by $k$
and record the multiplicities of the terms $(k,d_y,\mathbf1_A(y))$.
At each trial interval, bound the terms $\phi(v_y)$ at its
midpoint and their derivatives on the whole interval, where
$v_y$ is the likelihood ratio. On either half of the interval,
the resulting affine upper bound on a downset's score is
compared with $t$ times the affine lower bound on the full-row
score. It suffices to check the left endpoint, midpoint, and
right endpoint. Use a lower enclosure of $t$ in this comparison,
since the true full-row score is nonnegative.

Round each affine upper bound upward to a multiple of $2^{-100}$
before summing. Split each scaled integer into a signed quotient
and a nonnegative remainder in base $2^{55}$. The weighted sums
of each part fit in signed 64-bit arithmetic, as checked before
summing, and carrying the remainders preserves their exact sum.
The scalar reference bounds are rounded downward in the same
units. The verifier accepts 150 intervals at depth
at most 63. The analytic endpoints overlap the middle range.

## Consequences for quantizers

The scalar rectangle verifier gives $\eta<C_{10}(\rho)/(2068/1000)$.
The conditional-pair argument in the nine-symbol proof gives the
three-coordinate coefficient $[\eta+2C_{10}(\rho)/\ln10]/3$.
Its product with $2218/1000$ is strictly below $C_{10}(\rho)$.
Since $\ln9<2218/1000$, this includes every quantizer with at most
nine outputs. Equalizing the other nine probabilities maximizes
entropy for a fixed positive atom of mass $k/1000$. The verifier
bounds this entropy by the cutoff whenever $k$ lies outside
6 through 242.

Run with assertions enabled and NumPy installed.

    python3 attempts/courtade-kumar-qary/code/verify_ten_symbol_flat_pair.py
