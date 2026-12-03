---
problem: courtade-kumar-qary
date: 2026-12-01
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For uniform $X\in[10]^3$ and independent ten-symbol
   symmetric noise at $0<\alpha<9/10$, every deterministic quantizer
   with ten equiprobable output labels satisfies
   $I(f(X);Y)\le I(X_1;Y_1)$. The only equality cases are permuted
   coordinate projections.

## Grouped fiber profiles

Apply the [balanced nine-symbol construction](2026-12-01-m7mdd77-balanced-nine-symbol-three-coordinate.md)
at $q=10$, with $k=100$, $N=1000$, $\rho=1-10\alpha/9$, and
$b=(1-\rho)/10$. The profiles bound all compressed size-$k$
nonslab fibers on an axis maximizing the sum of squared slice sizes.
They majorize the posterior using
$u=kb^3+c_1b^2\rho+c_2b\rho^2+z\rho^3$.

To construct the two-dimensional row-plus-column majorants,
first take the concave envelope of the exact integer prefix maxima
at each slice size and maximum side length. Multiply by $2^{18}$.
A constant-slope block has integer prefix totals at its endpoints.
If a block has length $d$ and total $a$, use
$\lfloor a/d\rfloor +1$ for its first $a\bmod d$ entries and
$\lfloor a/d\rfloor$ for the remaining entries. Every interior
prefix is at least the linear interpolation, and the block total
stays $a$. Sorting the assembled slopes from largest to smallest
can only increase the prefix sums, with exact preservation of
the total.

Use these integer row-plus-column majorants in the three-dimensional
construction. The coefficient prefix maxima are again rounded upward
at resolution $2^{-18}$ with their last entries unchanged at
$300k$ and $30k$. The nonincreasing coefficient slopes align with
the membership ranks. The checker obtains 86 profiles from
5,921,636 eligible slice-size vectors, and bounds the coefficients
by $0\le c_1\le300$ and $0\le c_2\le30$.

## Endpoints, verification, and equality

The maximal degree-one squared norm over the profiles is
$A=9-121/625$. The quadratic and cubic coefficients of $u/(k/N)$
are bounded in absolute value by 57 and 39. With
$h=\rho(57+39\rho)$, the verifier checks
$9(1-3\rho)>(1+9\rho)(A+(32/5)h+h^2)$ at $\rho=2^{-12}$.
As in the nine-symbol proof, this gives the strict high-noise
comparison.

For $0<\alpha\le2^{-18}$, use the balanced nine-symbol
outside-mass entropy estimate with weights $w=c_2/9$ on $z=0$.
The minimum flux $k^{-1}\sum_{z=0}w$ is $46/45$.
The endpoint verifier checks the weighted entropy gain for
every profile against the coordinate loss bound
$\alpha[\ln(1/\alpha)+1+\ln9]$.

The middle comparison on $[2^{-12},1-2^{-18}]$ in $\rho$
accepts 180 intervals at depth at most 19. The certified
fiber-score gap is at least $2380033/35184372088832000$
nats. Both analytic endpoint bounds overlap this interval.

Every nonslab fiber is strictly worse than a slab. A partition
into slabs uses one common coordinate because slabs on distinct
axes intersect. This gives the stated equality cases.

Run with assertions enabled and NumPy installed.

    python3 attempts/courtade-kumar-qary/code/verify_balanced_ten_symbol_three_coordinates.py

## Dead ends

One common exact denominator across all real-valued slice
majorants overflowed signed 64-bit coefficients. The block
rounding above keeps the exact profile totals and preserves
every required prefix inequality inside the integer range.
