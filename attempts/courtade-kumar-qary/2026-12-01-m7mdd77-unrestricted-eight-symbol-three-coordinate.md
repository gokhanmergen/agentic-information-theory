---
problem: courtade-kumar-qary
date: 2026-12-01
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For uniform $X\in[8]^3$ and independent eight-symbol
   symmetric noise on its coordinates, the only maximizers of
   $I(f(X);Y)$ over $f:[8]^3\to[8]$ are coordinate projections with
   permuted output labels, for every $0<\alpha<7/8$.

## Reductions and endpoints

Write $q=8$, $N=q^3$, $L=q^2$, and $\rho=1-q\alpha/(q-1)$. The
[flat-pair proof](2026-11-30-m7mdd77-eight-symbol-flat-pair.md)
rules out output entropy at most $1997/1000$ nats. Above this
threshold all eight output labels occur, with fiber sizes $9$ through
$141$. The [balanced proof](2026-11-30-m7mdd77-balanced-eight-symbol-three-coordinate.md)
settles the uniformly distributed output law. It also gives
$F_A\le F_\ell=C_q(\rho)/q$ for size-$L$ fibers, where
$F_A=(|A|/N)D(P_AW^{\otimes3}\Vert U_3)$ is the information
contribution of a uniform law $P_A$ on the fiber $A$.

The [general endpoint bounds](2026-11-29-m7mdd77-noise-endpoints.md)
apply at high noise for $0<\rho\le1/[N(q-1)(3+q-1)]$. At low
noise they give an entropy deficit of at least $q/N^2$ for every
unequal size pattern. The coordinate information loss is at most
$\alpha[1+\ln((q-1)/\alpha)]$ is less than $17\cdot2^{-20}<q/N^2$
when $0<\alpha\le2^{-20}$. This uses $\ln2<7/10$ and $\ln7<2$
and monotonicity of the loss bound. The two comparisons overlap the
interval $[2^{-16},1-2^{-20}]$ in $\rho$.

## Bounds for individual fiber sizes

Apply the [seven-symbol grouping construction](2026-11-30-m7mdd77-unrestricted-seven-symbol-three-coordinate.md)
with $q=8$. For $k\le89$ and $k\ne L$, enumerate the feasible
slice-size tuples on an axis maximizing the squared marginal counts.
For each class with a fixed largest slice, take prefix maxima of the
first two nonconstant coefficient vectors. Rescale these prefix
maxima outward to multiples of $2^{-20}$ before taking the concave
majorant. The final totals $3q^2k$ and $3qk$ are unchanged.
The two slope vectors, sorted in parallel with the membership
indicators, majorize the posterior coefficients together. This
leaves 2,877 profiles from 9,824,432 eligible slice tuples.

Write $g_k=kF_\ell-LF_A$. The grouped profiles give one lower
bound on $g_k$. Two further bounds hold for every $k$. First the
flat-pair argument gives
$$
g_k\ge\frac{kC_q(\rho)}q
  \left[1-B\ln(N/k)\right],
\qquad
B=\frac{1000/1851+2(10000/20794)}3.
$$
Second, the data processing bound
$D(P_AW^{\otimes3}\Vert U_3)\le\ln(N/k)$ gives
$$
g_k\ge\frac{k}q\,[C_q(\rho)-\ln(N/k)].
$$
The verifier uses the greatest available bound. This covers
sizes $90$ through $141$ without constructing their profiles. For
$k=L$, the balanced result provides $g_L\ge0$, and both extra
bounds are nonpositive.

For each trial interval, the code bounds the profile scores using
outward-rounded midpoint values and derivative intervals as in the
six-symbol verifier. Monotonicity of $C_q$ gives appropriate endpoint
values for the two extra bounds. It minimizes the sum of the lower
bounds over size sequences summing to $N$, tracking whether a prefix
already differs from the balanced pattern. The permitted size range
contains 7,840,054,735 unequal unordered patterns. The dynamic
program includes every one and accumulates with integer floor rounding.
Dividing its minimum by $L$ bounds the information gap.

The verifier accepts 241 intervals at depth at most
20. The middle-range information gap is at least $775395/1152921504606846976$
nats for the compared patterns. The analytic endpoints and the balanced
case then give the full claim.

## Dead ends

Enumerating every slice tuple through size 141 would inspect over
230 million candidate tuples before applying the extent restrictions.
Using just the flat-pair bound for the omitted sizes left gaps near
low noise. Adding the noiseless entropy bound retains enough
precision there while keeping the enumerated range smaller.

Run the following with assertions enabled and NumPy installed.

    python3 attempts/courtade-kumar-qary/code/verify_eight_symbol_flat_pair.py
    python3 attempts/courtade-kumar-qary/code/verify_balanced_eight_symbol_three_coordinates.py
    python3 attempts/courtade-kumar-qary/code/verify_unrestricted_eight_symbol_three_coordinates.py
