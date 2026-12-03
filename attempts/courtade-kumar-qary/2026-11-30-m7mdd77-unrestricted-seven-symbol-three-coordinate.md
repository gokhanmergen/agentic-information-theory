---
problem: courtade-kumar-qary
date: 2026-11-30
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For uniform $X\in[7]^3$ and independent seven-symbol
   symmetric noise on each coordinate, the only maximizers of
   $I(f(X);Y)$ over $f:[7]^3\to[7]$ are coordinate projections with
   permuted output labels, at every $0<\alpha<6/7$.

## Reductions and endpoints

Set $\rho=1-7\alpha/6$ and $N=343$. Use nats throughout. The
[conditional-pair comparison](2026-11-30-m7mdd77-seven-symbol-flat-pair.md)
settles output entropy at most $233/125$ nats. Any law above
that ceiling has seven positive fiber sizes, all between $9$
and $103$. The [balanced proof](2026-11-30-m7mdd77-balanced-seven-symbol-three-coordinate.md)
settles equal output sizes and gives the bound $F_A\le C_7/7$
for every individual size-$49$ fiber, where $F_A$ is its contribution
to the quantizer's mutual information.

The [general high-noise bound](2026-11-29-m7mdd77-noise-endpoints.md)
gives uniqueness for $0<\rho\le1/[343\cdot6\cdot9]=1/18522$.
It also gives an entropy deficit at least $7/343^2=1/16807$
for every unequal output size pattern. The coordinate information
loss is at most $\alpha[1+\ln(6/\alpha)]$. For
$0<\alpha\le2^{-18}$ it is at most $154/(10\cdot2^{18})$,
using $\ln2<7/10$ and $\ln6<18/10$. This is below $1/16807$.
These two endpoints overlap the middle interval
$[2^{-15},1-2^{-18}]$ in $\rho$.

## Middle interval

Apply the [six-symbol grouping construction](2026-11-30-m7mdd77-unrestricted-six-symbol-three-coordinate.md)
with seven symbols. Compress each fiber to a downset, then use
an axis whose sum of squared slice sizes is greatest. The
Cauchy–Schwarz restriction on a candidate slice side length is
$6R^2+(k-R)^2\le6B$, in the notation of that construction.
This limits both side lengths of every nested slice. Bound each
slice posterior by aligning the sorted membership indicators and
the coefficient slopes of its row-plus-column count envelope.
Combining the slices bounds the whole fiber score by a cubic
profile.

For each fiber size $k\ne49$, and for each largest slice size,
the verifier enumerates eligible slice tuples in batches and
takes the exact prefix maxima of each of the first two
nonconstant coefficient vectors. The slopes of the corresponding
concave envelopes majorize these coefficient vectors. Their totals
are $147k$ and $21k$, respectively, for every slice tuple.
Aligning their ranks with the $k$ membership indicators
majorizes the virtual posterior throughout the noise range.
Thus the verifier needs one bounding profile per largest slice
size. The size-$49$ bound comes from the balanced proof.
The enumeration reduces 10,511,889 eligible slice-size tuples
to 2,834 coefficient profiles, with 149,733 distinct coefficient
terms when counted separately by fiber size.

For each trial interval the shared arithmetic in the six-symbol
checker gives a lower bound $g_k$ on $kF_\ell-49F_A$, with
$F_\ell=C_7/7$ the slab score. It encloses the midpoint values
and derivatives, uses directed dyadic and binary64 interval
arithmetic, and sums conservatively rounded integers. The
size-$49$ bound is $g_{49}=0$. On a size pattern, the sum of
its bounds divided by $49$ is a lower bound on the information gap.

### Summing the fiber bounds

The verifier minimizes over all sequences of seven sizes in
$9,\ldots,103$ summing to $343$, excluding the balanced
sequence. This includes every pattern above the entropy cutoff.
There are 73,649,678 unequal unordered patterns in this size
universe, by counting partitions into seven parts between 9 and 103.
For a prefix of length $j$, store the least sum of weights for
each total size among prefixes already containing a size
different from $49$. Appending any allowed size extends these
prefixes. Appending a size other than $49$ to the all-$49$
prefix adds a second possible transition with starting weight zero.
At length seven the state at total $343$ is the required minimum.

The dynamic program uses signed integer weights, shifted down
with floor rounding when needed to keep their sums in range.
A strictly positive minimum certifies the whole trial interval
for every pattern. Failed intervals are bisected. The endpoint
bounds and the balanced comparison then give the claim,
including uniqueness.
The verifier accepts 203 intervals at depth at most 19.
The certified information gap throughout the middle range
for the compared patterns is at least
$4378291/1182687483393998848$ nats.

Run the following with assertions and NumPy enabled where used.

    python3 attempts/courtade-kumar-qary/code/verify_seven_symbol_flat_pair.py
    python3 attempts/courtade-kumar-qary/code/verify_balanced_seven_symbol_three_coordinates.py
    python3 attempts/courtade-kumar-qary/code/verify_unrestricted_seven_symbol_three_coordinates.py

## Dead ends and scope

Explicitly listing all positive seven-label size patterns would
require hundreds of millions of tuples. Per-size score bounds
allow the dynamic program to work with only the prefix length
and total size. This argument uses the catalog's constrained
slice method and seven-symbol entropy reduction. The original
[Courtade–Kumar paper](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf)
and [Formal Conjectures statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Paper/CourtadeKumar/)
treat binary inputs.
