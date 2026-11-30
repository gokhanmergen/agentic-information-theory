---
problem: courtade-kumar-qary
date: 2026-11-30
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For uniform $X\in[6]^3$ and quantizers with six
   equiprobable labels, the only maximizers of $I(f(X);Y)$
   are permuted coordinate projections, for every $0<\alpha<5/6$.

Set $\rho=1-6\alpha/5$, $b=(1-\rho)/6$, $N=216$, $k=36$, and
$p=k/N=1/6$. Work in nats. It suffices to compare each size-$36$
fiber with a coordinate slab. A partition into six slabs uses a
common coordinate since slabs on different coordinates intersect.

## Constrained slice profiles

Apply the [coordinate compression](2026-11-29-m7mdd77-ternary-three-coordinate.md).
Incomparable slices give a strict score increase under two-symbol
compression, while moving comparable slices only permutes the
coordinate symbols. Hence a fiber that compresses to a slab
gains strictly unless it was already a slab.

For the compressed downset use the construction in the
[unrestricted five-symbol proof](2026-11-30-m7mdd77-unrestricted-quinary-three-coordinate.md),
with six symbols throughout. Choose the axis with the largest
squared sum of slice sizes. The Cauchy–Schwarz condition on a
candidate side length uses $5R^2+(k-R)^2\le5B$. Construct the
row-plus-column prefix majorants over all eligible six-by-six
downsets and add them to the sorted membership contributions
rank by rank.

The slice tuple with one size $36$ and five zeros is exactly a
slab. After excluding it there are 2,100 eligible tuples. Their
virtual posterior entries have the form
$$
u=kb^3+c_1 b^2\rho+c_2 b\rho^2+z\rho^3.
$$
Because majorization preserves totals, $\sum_y u_y=k$, and
convexity bounds the fiber's contribution by
$N^{-1}\sum_y\phi_p(u_y)$. At $\rho=1$, exactly $k$ entries
have $z=1$. In every tuple the verifier checks
$0\le c_1\le108$, $0\le c_2\le18$, and $c_2\le10$ on the
entries with $z=0$. These bounds also give $0\le u\le1$ by
comparison with $(6b+\rho)^3=1$.

## High noise

Put $v=u/p=1+\rho a+\rho^2 d+\rho^3 e$. Expanding the
posterior gives
$$
a=\frac{6c_1}{k}-3,\qquad
d=3-2\frac{6c_1}{k}+\frac{36c_2}{k},\qquad
e=-1+\frac{6c_1}{k}-\frac{36c_2}{k}+6z.
$$
The coefficient bounds give $|d|\le33$ and $|e|\le23$.
The exact enumeration checks that the maximum of
$N^{-1}\sum_y a_y^2$ is $5-49/162<19/4$.
For $g=(v-1)/\rho$, the triangle inequality in normalized
$L^2$ gives
$$
\mathbb E g^2\le\frac{19}{4}+\frac92 h+h^2,
\qquad h=\rho(33+23\rho),
$$
using $\sqrt5<9/4$. Since $v\ge(1-\rho)^3\ge1-3\rho$,
the second derivative of $v\ln v-v+1$ bounds the candidate
contribution divided by $p$ above by
$\rho^2\mathbb E g^2/[2(1-3\rho)]$. For the slab, the
corresponding lower bound is $5\rho^2/[2(1+5\rho)]$.
The verifier checks the strict comparison at $\rho=2^{-12}$.
It holds at every smaller positive $\rho$ by monotonicity of the
normalized bounds.

## Low noise

The entropy increase of the virtual output law $u/k$ from
$\ln k$ is $-k^{-1}\sum_y u_y\ln u_y$. Put
$E=k^{-1}\sum_{z=0}u_y$. The exact profile check gives
$\sum_{z=0}c_2/(5k)\ge 11/10$, so
$E\ge (11/10)\alpha\rho^2$ because $b=\alpha/5$.
For $0<\alpha\le2^{-36}$ the coefficient bounds give
$u\le (201/100)\alpha$ on $z=0$, while
$u\ge\rho^3\ge999/1000$ on $z=1$.
Using $-\ln u\ge1-u$ on the latter entries gives their entropy
contribution at least $\rho^3 E$, since
$\sum_{z=1}(1-u_y)=kE$.

Together these estimates make the entropy increase greater than
$$
\frac{1099}{1000}\alpha
\left[\ln(1/\alpha)+\frac{299}{1000}\right].
$$
Here $(11/10)\rho^2>1099/1000$ and
$\ln(201/100)<7/10$. The bound is strictly greater than
$\alpha[\ln(1/\alpha)+1+\ln5]$, which bounds the slab's
entropy increase above. This last inequality follows from
$\ln2>11/16$ and $\ln5<17/10$ and is checked by the verifier.

## Middle interval and equality

The [exact verifier](code/verify_balanced_six_symbol_three_coordinates.py)
uses the same directed interval arithmetic as the five-symbol
proof to cover $[2^{-12},1-2^{-36}]$ in $\rho$. Its last
endpoint corresponds to $\alpha=(5/6)2^{-36}$ and overlaps
the low-noise comparison. It checks 131 accepted intervals
at maximum depth 35. Each middle-interval fiber gap is at least
$28669/10133099161583616$ nats. Both endpoint comparisons
are strict for non-slab profiles, so the compression equality
argument gives the claimed unique maximizers throughout.

Run with Python assertions enabled and NumPy installed.

    python3 attempts/courtade-kumar-qary/code/verify_balanced_six_symbol_three_coordinates.py
