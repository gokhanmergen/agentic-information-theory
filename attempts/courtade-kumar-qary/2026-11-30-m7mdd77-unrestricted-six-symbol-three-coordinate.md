---
problem: courtade-kumar-qary
date: 2026-11-30
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For uniform $X\in[6]^3$ and independent six-symbol
   symmetric noise on each coordinate, the only maximizers of
   $I(f(X);Y)$ over $f:[6]^3\to[6]$ are coordinate projections with
   permuted output labels, for every $0<\alpha<5/6$.

## Reductions and endpoints

Work in nats and set $\rho=1-(6/5)\alpha$ and $N=216$. The
[conditional-pair result](2026-11-30-m7mdd77-six-symbol-flat-pair.md)
rules out fewer than six used labels and any output law of entropy
at most $1711/1000$ nats. The [balanced six-symbol proof](2026-11-30-m7mdd77-balanced-six-symbol-three-coordinate.md)
settles the balanced partition, with equality exactly for the
permuted coordinate projections. For an individual fiber of size
$36$ the balanced proof also gives a score upper bound equal to
the score of a coordinate slab.

Among the $6{,}023{,}602$ positive six-label size patterns, the
entropy ceiling excludes $5{,}826{,}740$. After omitting the
balanced pattern, $196{,}861$ unequal patterns remain. The
[verifier](code/verify_unrestricted_six_symbol_three_coordinates.py)
generates them using the exact monotone counts from the
conditional-pair verifier. Their fiber sizes range from $9$ to $71$.

The [general high-noise theorem](2026-11-29-m7mdd77-noise-endpoints.md)
gives uniqueness for
$0<\rho\le1/[N(6-1)(3+6-1)]=1/8640$.
The same attempt proves that a nonuniform output law has entropy
at most $\ln6-6/N^2=\ln6-1/7776$. For the projection, its information
loss from $\ln6$ is at most $\alpha[1+\ln(5/\alpha)]$.
For $0<\alpha\le2^{-17}$ this is bounded above by
$146/(10\cdot2^{17})<1/7776$, using $\ln 2<7/10$ and
$\ln5<17/10$. Thus every unequal pattern is strictly suboptimal
at this endpoint. The dyadic middle range
$[2^{-14},1-2^{-17}]$ in $\rho$ overlaps both comparisons.

## Middle interval

Use the [constrained slice majorants](2026-11-30-m7mdd77-unrestricted-quinary-three-coordinate.md)
with six symbols. Compress each individual fiber to a downset
and select an axis maximizing its squared sum of slice sizes.
Writing the slice sizes as $s_i$ and their squared sum as $B$,
a candidate side length $w$ of slice $i$ implies
$$
R=\sum_j \max\!\left(\left\lceil s_j/6\right\rceil,\,
                            w-\max(s_i-s_j,0)\right).
$$
The first marginal count on the corresponding transverse axis
is at least $R$, by nesting. Cauchy–Schwarz on its five other
counts gives the necessary inequality $5R^2+(k-R)^2\le5B$.
This bounds both side lengths for each slice. For any allowed
slice size and side-length bound, take the concave envelope of
the prefix maxima of the sorted row-plus-column counts over the
eligible two-dimensional downsets. Combine its slopes with
the sorted membership indicators and align the ranks across
slices as in the five-symbol proof.

This bounds each fiber's convex posterior score by a cubic
profile from one of 487,369 eligible slice-size vectors, for
the sizes other than $36$. At a fixed fiber size $k$, group
those profiles by their largest slice size. For each group,
majorize the coefficient vectors of $b^2\rho$ and $b\rho^2$
separately by taking the slopes of the concave envelopes of
their prefix maxima. The corresponding totals are $108k$
and $18k$ in every profile, so the envelopes preserve them.
Sort these slopes in the same rank order as the $k$ indicators
of $\rho^3$. All multipliers are nonnegative, and the largest-$j$
sum of a sum is bounded by the sum of the largest-$j$ sums.
The grouped profile therefore majorizes every profile in
its group. This leaves 1,328 profiles, with exactly rational
coefficients.

For size $36$, use the balanced fiber bound directly. The
reference slab has score $F_\ell=C_6/6$.
Adding the per-size bounds on $kF_\ell-36F_A$ over a size pattern
and dividing by $36$ gives a lower bound on the information gap.
The shared interval verifier encloses the midpoint and derivative
of these comparisons. It uses dyadic bounds for the reference,
outward-rounded binary64 arithmetic for candidate terms, and
checked integer sums over profiles and patterns. The elementary
logarithm bound is the one in the five-symbol proof.
The verifier accepts 167 intervals at maximum bisection depth 18.
The certified middle-interval information gap for all compared
patterns is at least $11300129/547187354725515264$ nats.

Run the three verifiers with Python assertions enabled and NumPy
installed for the cube comparisons.

    python3 attempts/courtade-kumar-qary/code/verify_six_symbol_flat_pair.py
    python3 attempts/courtade-kumar-qary/code/verify_balanced_six_symbol_three_coordinates.py
    python3 attempts/courtade-kumar-qary/code/verify_unrestricted_six_symbol_three_coordinates.py

## Dead ends and related work

The output-entropy bound alone leaves the $196{,}861$ patterns
listed above. Direct enumeration would require comparing
downsets in six-by-six-by-six grids. The slice comparison instead
groups them by constrained slice sizes. The preceding attempts
document why independent, unconstrained slice bounds can lose
the information gap near balance.

I checked the [original Courtade–Kumar paper](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf),
the [Formal Conjectures statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Paper/CourtadeKumar/),
and searched for the six-symbol, three-coordinate case. The
references above concern binary inputs. This attempt combines the
catalog's endpoint theorem and constrained-slice method with a
six-symbol entropy reduction.
