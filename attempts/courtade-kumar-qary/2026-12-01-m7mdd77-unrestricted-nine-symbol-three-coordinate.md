---
problem: courtade-kumar-qary
date: 2026-12-01
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For uniform $X\in[9]^3$ and independent nine-symbol
   symmetric noise on its coordinates, the only maximizers of
   $I(f(X);Y)$ over $f:[9]^3\to[9]$ are coordinate projections with
   permuted output labels, for every $0<\alpha<8/9$.

## Reductions and endpoints

Set $q=9$, $N=q^3$, $L=q^2$, and $\rho=1-q\alpha/(q-1)$.
The [flat-pair comparison](2026-12-01-m7mdd77-nine-symbol-flat-pair.md)
rules out entropy at most $2113/1000$ nats. Any output law above
the cutoff has nine positive sizes from 7 through 188.
The [balanced proof](2026-12-01-m7mdd77-balanced-nine-symbol-three-coordinate.md)
settles the equal-size pattern and gives $F_A\le F_\ell=C_q(\rho)/q$
for individual size-$L$ fibers. Here
$F_A=(|A|/N)D(P_AW^{\otimes3}\Vert U_3)$ with $P_A$ uniform on $A$.

The [general endpoint bounds](2026-11-29-m7mdd77-noise-endpoints.md)
apply for $0<\rho\le1/[N(q-1)(3+q-1)]$. For unequal size patterns
at low noise the output entropy deficit is at least $q/N^2$.
The coordinate loss is at most $\alpha[1+\ln((q-1)/\alpha)]$,
which is less than $17.1\cdot2^{-20}<q/N^2$ on
$0<\alpha\le2^{-20}$ by monotonicity and the logarithm bounds
$\ln2<7/10$ and $\ln8<21/10$. The analytic regions overlap the
middle interval $[2^{-16},1-2^{-20}]$ in $\rho$.

## Fiber comparisons

For $7\le k\le99$ and $k\ne L$, apply the
[eight-symbol grouping construction](2026-12-01-m7mdd77-unrestricted-eight-symbol-three-coordinate.md).
The verifier groups 39,411,466 eligible slice-size vectors
into 3,861 profiles using the largest slice size. It uses
exact integer prefix maxima and rounds the two cumulative
coefficient vectors upward to multiples of $2^{-20}$ before
taking their concave envelopes. Their totals stay $3q^2k$ and $3qk$.
The aligned coefficient slopes majorize each fiber's posterior.
The balanced proof supplies the comparison at $k=L$.

Let $g_k=kF_\ell-LF_A$ and $S_k=\ln(N/k)$. The grouped
profiles bound $g_k$ from below. For every size, apply the
[conditional-pair bound](2026-12-01-m7mdd77-nine-symbol-flat-pair.md)
using 32 scalar contraction certificates in retention windows.
On the $j$th window the normalized scalar coefficient
$\eta/C_q$ is at most $1000/c_j$. For an interval crossing
window boundaries use the smallest $c_j$ among the windows
that it intersects. Since $\ln9>21972/10000$, this gives
$$
g_k\ge \frac{kC_q(\rho)}q
  \left[1-\frac{1000/c_j+2(10000/21972)}3 S_k\right].
$$
The scalar rectangle test certifies all ceilings using the same
convexity argument as the full-square scalar proof. It accepts
48,136 rectangles.

For the other bound, use
[Lindsey's edge-isoperimetric theorem](https://doi.org/10.1080/00029890.1964.11992272)
for products of complete graphs. The lexicographic initial segment
of size $k$ minimizes the edge boundary in the Hamming graph.
If $s_q(i)$ denotes the sum of the three base-$q$ digits of $i$,
each vertex $i$ in the initial segment has $s_q(i)$ neighbors
of smaller index. Thus every size-$k$ subset has at least
$3(q-1)k-2\sum_{i<k}s_q(i)$ directed outward edges. Let $b_k$ be
this expression divided by $k(q-1)$.

Write $u_y=k(P_AW^{\otimes3})(y)$. Outside $A$ one has $u_y\le3\alpha$,
since the symmetric channel starting at $y$ needs at least one error
to enter $A$. On $A$, $u_y\ge(1-\alpha)^3$. The outside mass is at
least $b_k\alpha(1-\alpha)^2$ by the one-error events. On the
inside, $-u_y\ln u_y\ge(1-\alpha)^3(1-u_y)$, and the sum
of $1-u_y$ on $A$ equals the sum of $u_y$ outside $A$.
These facts give a lower bound $E_k$ on
$H(P_AW^{\otimes3})-\ln k$:
$$
E_k=b_k\alpha(1-\alpha)^2
       [\ln(1/(3\alpha))+(1-\alpha)^3]\qquad(0<\alpha\le1/3).
$$
Use $E_k=0$ on other intervals by entropy monotonicity. Then
$g_k\ge k[C_q(\rho)-S_k+E_k]/q$.

## Verification

At each trial interval take the greatest of these available bounds
for each size. The last two formulas cover the sizes above
99 without generating their slice profiles. The dyadic midpoint
and derivative comparison for the grouped profiles is the same
as in the eight-symbol verifier. The analytic scalar and boundary
terms are evaluated with outward rounding in the direction
required by each inequality.

The verifier applies the
[eight-symbol minimum-weight recurrence](2026-12-01-m7mdd77-unrestricted-eight-symbol-three-coordinate.md)
to nine sizes with total $729$, excluding the equal-size pattern.
The size range includes 1,196,735,701,660 unequal unordered
patterns, all represented in the recurrence. Dividing the
minimum of the sum of the $g_k$ bounds by $L$ bounds the information gap.
The verifier accepts 352 intervals at depth at most
20, with a certified gap of at least $8807957/8310407949893763072$ nats.
The resulting information gap is strictly positive on the middle interval. The
low and high noise comparisons and the balanced case give the
claim on the entire admissible range.

## Dead ends

The full slice-size enumeration would examine over five billion
tuples before filtering by feasible extents. The uniform scalar
ceiling and the noiseless information bound left gaps when the
enumerated range was restricted. The retention-specific ceilings
and the edge-boundary entropy increase provide bounds for the
omitted sizes.

Run with assertions enabled and NumPy installed.

    python3 attempts/courtade-kumar-qary/code/verify_nine_symbol_flat_pair.py
    python3 attempts/courtade-kumar-qary/code/verify_balanced_nine_symbol_three_coordinates.py
    python3 attempts/courtade-kumar-qary/code/verify_unrestricted_nine_symbol_three_coordinates.py
