---
problem: courtade-kumar-qary
date: 2026-11-30
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claims

1. **[proved]** Let $P_A$ be uniform on a nonempty subset of $[6]^2$,
   let $U_2$ be uniform on the grid, and let $W$ be the six-symbol
   symmetric channel. For every $0<\alpha<5/6$,
   $D(P_AW^{\otimes 2}\Vert U_2)\le
   [C_6(\rho)/\ln 6]D(P_A\Vert U_2)$, where $\rho=1-6\alpha/5$
   and $C_6(\rho)$ is one-coordinate mutual information in nats.
2. **[proved]** For six-symbol inputs with $1\le n\le10$ independent
   uniform coordinates, every deterministic quantizer using at most
   five output labels has strictly less mutual information than a
   coordinate projection throughout $0<\alpha<5/6$.
3. **[proved]** At $n=3$, the strict comparison holds for every
   deterministic quantizer with output entropy at most $1711/1000$
   nats. This excludes $5{,}826{,}740$ of the $6{,}023{,}602$
   unordered positive six-label size patterns.

## Flat laws on two coordinates

The [five-by-five comparison](2026-11-29-m7mdd77-small-output-quantizers.md)
uses row and column compression. The same majorization works here.
For each fixed output on the opposite coordinate, the line-membership
weights are nonnegative and independent of the symbol being
compressed. The weighted sum of each line's contributions to the
largest $j$ entries is at most the sum of the weights times the
smaller of $j$ and that line's size. Initial segments attain this
bound for every $j$. The last channel multiplies each entry by
$\rho$ and adds a common term, preserving majorization. Applying
convexity of $x\ln x$ and then compressing the other axis bounds
the divergence for any set by that of a two-dimensional downset.

Let $k=|A|$, let $d_y$ be the sum of the row and column sizes
through output cell $y$, and let $z_y=\mathbf 1_A(y)$. The output
likelihood ratio relative to $U_2$ is
$$
v_y=(1-\rho)^2+\frac{6d_y}{k}\rho(1-\rho)+\frac{36z_y}{k}\rho^2 .
$$
The target comparison is $\mathbb E(v_Y\ln v_Y)\le t C_6(\rho)$
for $t=\ln(36/k)/\ln6$, with expectation over uniform $Y$.
A point, a full row or column, and the full grid give equality
by products of uniform laws and point masses. The verifier
compares all 919 remaining nonempty downsets strictly.

### High noise

Let $M$ be the sum of squared row and column sizes. The squared
norm of the degree-one component of the input likelihood ratio
is $(6M-2k^2)/k^2$. The verifier checks that this is less than
$(19/4)t$ for every compared shape. The full variance is
$36/k-1=6^t-1\le(35/2)t$ by convexity for $0\le t\le2$.
Coordinate noise multiplies the components of degrees one and two
by $\rho$ and $\rho^2$. Thus the output variance is bounded above
by $t\rho^2(19+51\rho^2)/4$.

Since $v_y\ge(1-\rho)^2\ge1-2\rho$, the divergence is at most the
variance divided by $2(1-2\rho)$ by Taylor's theorem. The same
argument for the coordinate law gives
$C_6(\rho)\ge5\rho^2/[2(1+5\rho)]$. The coordinate lower bound
times $t$ is strictly larger for $0<\rho\le2^{-8}$. Indeed
$5(1-2\rho)>(1+5\rho)(19+51\rho^2)/4$ at $\rho=2^{-8}$,
and the two sides are decreasing and increasing, respectively.

### Low noise

Write $u_y=k(P_AW^{\otimes2})(y)$, which is at most one by
double stochasticity, and $E=k^{-1}\sum_{y\notin A}u_y$.
For $y\notin A$, the transition from $X=y$ is absent, so
$u_y\le1-(1-\alpha)^2\le2\alpha$. For $y\in A$, the same
term gives $u_y\ge(1-\alpha)^2$. The outward directed
single-coordinate boundary has size $12k-M$. The exact
check gives $(12k-M)/(5k)>(1089/1000)t$. Counting only the
one-error transitions therefore bounds $E$ below by
$(1089/1000)t\alpha(1-\alpha)$.

The increase in entropy from $\ln k$ is
$-k^{-1}\sum_y u_y\ln u_y$. The outside contribution is at least
$E[\ln(1/\alpha)-\ln2]$. Since $-\ln u_y\ge1-u_y$ and
$\sum_{y\in A}(1-u_y)=kE$, the inside contribution is at
least $(1-\alpha)^2 E$. Hence for $0<\alpha\le2^{-40}$
the entropy increase exceeds
$$
\frac{1088}{1000}t\alpha
\left[\ln(1/\alpha)+\frac{299}{1000}\right].
$$
The constants follow from $(1-\alpha)^2\ge999/1000$,
$(1089/1000)(1-\alpha)\ge1088/1000$, and $\ln 2<7/10$.
The last display is larger than
$t\alpha[\ln(1/\alpha)+1+\ln5]$ using $\ln2>11/16$
and $1+\ln5<27/10$. That expression bounds
$t(\ln6-C_6(\rho))$ above, giving the required divergence comparison.

### Middle interval

The [exact checker](code/verify_six_symbol_flat_pair.py) encloses the
midpoint value and derivative of the signed divergence gap using
outward-rounded dyadic numbers. It certifies 103 intervals at maximum
depth 39 across $[2^{-8},1-2^{-40}]$ in $\rho$. The last endpoint
corresponds to $\alpha=(5/6)2^{-40}$, which overlaps the low-noise
comparison.

## Application to quantizers

Put $c=1571/1000$ and $r=C_6(\rho)/\ln6$. The
[scalar contraction verifier](code/verify_small_output_contraction.py)
checks that the uniform-reference single-coordinate KL coefficient
$\eta$ satisfies $r\le\eta<C_6(\rho)/c$. The lower bound follows
by testing a point mass.

For $n\ge2$, consider a uniform law $P_A$ on a nonempty fiber and
put a uniformly chosen pair $B$ of coordinates last in the
relative-entropy chain rule. By convexity, conditioning each
output block on all earlier input coordinates upper-bounds the
conditional output divergence given the earlier outputs.
Use $\eta$ for each of the first $n-2$ coordinates. The
conditional input law of the last pair is uniform on a subset,
so claim 1 bounds its contraction by $r$.

The mean of $H(X_{B^c})$ over all pairs is at least
$(n-2)H(X)/n$. To prove this, expand each $H(X_{B^c})$ along a
fixed coordinate order. Its terms are bounded below by the terms
of the full entropy expansion at the included coordinates because
the latter condition on more variables. Each coordinate is
included with probability $(n-2)/n$. Consequently the last
pair's average conditional input divergence is at least
$(2/n)D(P_A\Vert U_n)$. Since $\eta\ge r$, averaging the
contraction upper bounds gives
$$
D(P_AW^{\otimes n}\Vert U_n)
\le\left[\frac{n-2}{n}\eta+\frac{2}{n}r\right]D(P_A\Vert U_n).
$$
The quantizer's output-divergence average is its mutual
information with the noisy word. Its input-divergence average
is its output entropy. At $n=3$ the verifier checks that
$(1711/3000)(1/c+2/\ln6)<1$, proving claim 3. For
$2\le n\le10$ the bound is strongest at small $n$ because
$r\le\eta$. The verifier checks
$(\ln5)(8/c+2/\ln6)/10<1$, proving claim 2 in these dimensions.
For $n=1$, the data-processing inequality is strict when
the quantizer merges two symbols. Those symbols have different
conditional noisy distributions for $\rho>0$.

For claim 3's count, enumerate the first four sizes of a sorted
positive pattern and determine the sum of the last two sizes.
Their contribution to the output entropy increases as they
approach equality. This permits an exact binary search among
them using interval bounds for the integers times their
logarithms. The checker asserts that no comparison it uses
is undecided at its precision.

Run with Python assertions enabled.

    python3 attempts/courtade-kumar-qary/code/verify_six_symbol_flat_pair.py

## Dead ends and scope

The dimension-free scalar capacity-ratio test applied directly
to five used labels fails at $\rho=t=1/2$ in the
[earlier small-output attempt](2026-11-29-m7mdd77-small-output-quantizers.md).
Using a conditional pair gives a stronger, dimension-dependent
bound for deterministic quantizers. Output laws above the
entropy ceiling still require a separate comparison.

I checked the original [Courtade–Kumar paper](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf),
the [Formal Conjectures statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Paper/CourtadeKumar/),
and searches for six-symbol output-label bounds and flat-set contraction
on the symmetric channel. The two references treat binary inputs.
The six-symbol comparisons here extend the catalog's five-symbol
conditional-pair method.
