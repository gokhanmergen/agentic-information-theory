---
problem: courtade-kumar-qary
date: 2026-12-01
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For uniform $X\in[9]^3$, every deterministic quantizer
   with nine equiprobable output labels satisfies
   $I(f(X);Y)\le I(X_1;Y_1)$ under independent nine-symbol symmetric noise
   at every $0<\alpha<8/9$. Equality holds exactly for permuted
   coordinate projections.

## Grouped fiber profiles

Use the [balanced eight-symbol argument](2026-11-30-m7mdd77-balanced-eight-symbol-three-coordinate.md)
with $k=81$, $N=729$, $\rho=1-9\alpha/8$, and $b=(1-\rho)/9$.
The grouped comparison of nonslab fibers uses an axis with the
greatest sum of squared slice sizes. Its side-length constraint is
$8R^2+(k-R)^2\le8B$, where $B$ is that greatest sum and $R$ is the
lower bound for a row or column size in the two-dimensional
marginal. The verifier processes 781,893 eligible slice-size vectors
and constructs 68 bounding profiles. It uses the
[eight-symbol prefix rescaling](2026-12-01-m7mdd77-unrestricted-eight-symbol-three-coordinate.md)
to bound the two nonconstant coefficient vectors with rational slopes.
The exact totals are $243k$ and $27k$. Aligning both vectors with
the membership indicators gives the posterior majorant
$u=kb^3+c_1b^2\rho+c_2b\rho^2+z\rho^3$.
The checker verifies $0\le c_1\le243$ and $0\le c_2\le27$.

## Endpoints and middle interval

For the high-noise estimate, the largest degree-one squared norm
over the profiles is $A=8-1400/6561$. The quadratic and cubic
coefficients of $u/(k/N)$ are bounded in absolute value by 51
and 35, respectively. With $h=\rho(51+35\rho)$, the verifier
checks $8(1-3\rho)>(1+8\rho)(A+6h+h^2)$ at $\rho=2^{-12}$.
As in the balanced eight-symbol proof, the variance and density
bounds imply a strict comparison for $0<\rho\le2^{-12}$.

For low noise, the minimum weighted outside flux,
$k^{-1}\sum_{z=0}c_2/8$, is $37/36$. The verifier applies the
balanced eight-symbol entropy-increase estimate to each profile,
with $w=c_2/8$ and $0<\alpha\le2^{-16}$. It compares the lower
bound on the fiber's entropy increase against the upper bound
$\alpha[\ln(1/\alpha)+1+\ln 8]$ for the coordinate.

The directed interval calculation on
$[2^{-12},1-2^{-16}]$ in $\rho$ passes 158 intervals at depth
at most 17. Its certified fiber-score gap is at least
$447797/17099604835172352$ nats. The analytic endpoints
overlap this interval.

A nonslab fiber is strictly worse than a slab. The slabs in a
partition all use the same coordinate since slabs on distinct
axes intersect, which gives the stated equality cases.

    python3 attempts/courtade-kumar-qary/code/verify_balanced_nine_symbol_three_coordinates.py

Run with Python assertions enabled and NumPy installed.

## Scope

This claim covers nine equiprobable outputs. The original
[Courtade–Kumar paper](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf)
and the
[Lean formalization of the general binary case](https://github.com/dpwoodru/general-courtade-kumar-lean)
concern binary inputs. The searches for nine-symbol comparisons
located the smaller-alphabet catalog attempts and binary results.
